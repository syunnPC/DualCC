-- SPDX-License-Identifier: Apache-2.0
import ReturnSim

namespace Dual

-- The source may belong to the dying frame. Read its bytes before
-- unwinding, while the destination remains public in the resumed frame.
theorem DataRel.object {l v m tr st view a mode flags}
    (h : DataRel l v m tr st view a mode flags) (ok : l.Valid) {dst src n : Nat} {u : Storage}
    (visible : ∀ j < n, l.public (dst+j))
    (copy : ∀ j < n, u.mem (dst+j) = m (src+j))
    (outside : ∀ p, ¬l.work p → (p < dst ∨ dst+n ≤ p) → u.mem p = st.mem p)
    (same : u = {st with mem := u.mem}) (warm : Warm l u.mem) :
    DataRel l v (blit m dst src n) tr u view a mode flags := by
  have privateByte (p) (dead : ¬l.public p) (work : ¬l.work p) : u.mem p = st.mem p := by
    apply outside p work
    apply Classical.byContradiction; intro bad
    apply dead
    simpa [Nat.add_sub_of_le (show dst ≤ p by omega)] using visible (p-dst) (by omega)
  rw [same]
  refine ⟨?_,?_,fun p pin => (privateByte p (fun pub => pub.2.1 pin)
    (fun w => (ok.work_private w).2 pin)).trans (h.pinned p pin),
    h.trace,h.rd,h.wr,h.obs,⟨h.fp.mode_eq,h.fp.flags_eq,h.fp.reserved⟩,warm⟩
  · intro r x hx
    obtain ⟨hr,rd⟩ := h.slots _ _ hx
    exact ⟨hr,(readLE_ext fun p lo hi =>
      privateByte p (fun pub => pub.1 (ok.level.inside hr lo hi).1)
        (fun w => ok.work_slot w hr lo hi)).trans rd⟩
  · intro p pub
    change u.mem p = _
    by_cases inside : dst ≤ p ∧ p < dst+n
    · rw [blit,if_pos inside]
      simpa only [Nat.add_sub_of_le inside.1] using copy (p-dst) (by omega)
    · have off : p < dst ∨ dst+n ≤ p := by omega
      rw [blit_outside off,outside p (fun w => (ok.work_private w).1 pub) off,h.user _ pub]

structure ObjectCapture (a : ISA) (l : StackMap) (s u : State) (fr : Frame)
    (r : Nat) (c : Call) (arg : Arg) (dst src n : Nat) : Prop where
  bytes : ∀ j < n, ResultRoute a s u fr r c arg (src+j) (dst+j)
  protect : ∀ p, ¬l.work p → (p < dst ∨ dst+n ≤ p) →
    Move.traceByte (u.reg a.fp) (captureImage a u (c.active a) arg) (resultMoves arg c.i.d false) p =
      .addr p ∧ ∀ j ∈ resultRegs (c.active a).cur arg false, RegCell.misses (u.reg a.fp) p j

theorem object_capture {a l s u fr r c arg dst src n v mem tr view mode flags m}
    (sent : Sent a s u fr r arg) (ok : CaptureOK a u m c arg)
    (route : ObjectCapture a l s u fr r c arg dst src n)
    (valid : l.Valid) (visible : ∀ j < n, l.public (dst+j))
    (source : ∀ j < n, s.mem (src+j) = mem (src+j))
    (h : DataRel l v mem tr u.storage view a mode flags) :
    DataRel l v (blit mem dst src n) tr (captureResult a u c arg) view a mode flags := by
  refine h.object valid visible (fun j hj => (result_byte sent (route.bytes j hj)).trans (source j hj))
    ?_ (Move.nonmem _ _ _) (capture_warm ok h.warm)
  intro p out off
  obtain ⟨path,protect⟩ := route.protect p out off
  rw [captureResult,Move.trace_exact,path,Move.byte]
  exact RegCell.unchanged _ _ _ protect

structure HiddenOK (a : ISA) (s : State) (m : Module) (fr : Frame) (r : Nat)
    (c : Call) (arg : Arg) (dst src : W) : Prop where
  x : fr.x.cur.arm = false
  arm : fr.a.cur.arm = true
  cx : c.x.cur.arm = false
  ca : c.a.cur.arm = true
  send : (activePlan a fr.x fr.a).result = some arg
  capture : (c.active a).result = some arg
  indirect : arg.indirect = true
  used : c.i.discard = false
  skip : a = .arm64 → SafeX (resultTransfer m fr.x r false true)
  skipPost : a = .arm64 → SafeX (resultTransfer m c.x c.i.d false false)
  safe : Move.Safe (s.reg a.fp) s.storage (hiddenCopy m (activePlan a fr.x fr.a) r arg)
  dstCell : CursorAction.get (s.reg a.fp) s.mem (hiddenCell (activePlan a fr.x fr.a).cur) = dst
  srcCell : CursorAction.get (s.reg a.fp) s.mem (slot r) = src

theorem hidden_send {a s m fr r c arg dst src} (env : Kernel) (ha : s.pc%4 = 0)
    (ok : HiddenOK a s m fr r c arg dst src) :
    ∃ t, Chain a env s (sendCode m fr r) t ∧
      t.storage = {s.storage with mem := blit s.mem dst.toNat src.toNat (m.region arg.ty).size} ∧
      (a = .amd64 → t.reg 0 = dst) := by
  cases a with
  | amd64 =>
    obtain ⟨u,k,st,echo,_⟩ := hidden_return_run .amd64 env s ha m fr.x r arg ok.send ok.x
      ok.indirect ok.safe
    obtain ⟨t,g,z,reg⟩ := skip_abi .amd64 env u (k.align ha) (resultTransfer m fr.a r false true)
      (by have e := result_project m fr.a r false true; rw [ok.arm] at e; exact e) (by nofun)
    rw [← ok.dstCell,← ok.srcCell]
    exact ⟨t,k.append g,z.trans st,fun _ => (reg 0 (by decide)).trans (echo rfl)⟩
  | arm64 =>
    have e := result_project m fr.x r false true
    rw [ok.x] at e
    obtain ⟨u,k,st,_⟩ := project_other .arm64 env s ha _ ok.skip
    change Chain _ _ _ (project false (resultTransfer m fr.x r false true)) _ at k
    rw [e] at k
    obtain ⟨t,g,z,_⟩ := hidden_return_run .arm64 env u (k.align ha) m fr.a r arg ok.send ok.arm
      ok.indirect (by rw [k.fp,st]; exact ok.safe)
    have mem : u.mem = s.mem := congrArg Storage.mem st
    rw [k.fp,mem,st] at z
    rw [← ok.dstCell,← ok.srcCell]
    exact ⟨t,k.append g,z,by nofun⟩

theorem hidden_post {a s m fr r c arg dst src} (env : Kernel) (ok : HiddenOK a s m fr r c arg dst src)
    (u : State) (ha : u.pc%4 = 0) :
    ∃ t, Chain a env u (afterCall m c) t ∧ t.storage = u.storage := by
  rw [afterCall,ok.used]
  have empty : resultTransfer m (c.active a) c.i.d false false = [] := by
    simp [resultTransfer,ok.capture,ok.indirect]
  cases a with
  | amd64 =>
    change resultTransfer m c.x _ _ _ = [] at empty
    rw [empty,List.append_nil]
    obtain ⟨t,k,st,_⟩ := skip_abi .amd64 env u ha (resultTransfer m c.a c.i.d false false)
      (by have e := result_project m c.a c.i.d false false; rw [ok.ca] at e; exact e) (by nofun)
    exact ⟨t,k,st⟩
  | arm64 =>
    change resultTransfer m c.a _ _ _ = [] at empty
    rw [empty,List.nil_append]
    obtain ⟨t,k,st,_⟩ := project_other .arm64 env u ha _ ok.skipPost
    have e := result_project m c.x c.i.d false false
    rw [ok.cx] at e
    change Chain _ _ _ (project false (resultTransfer m c.x c.i.d false false)) _ at k
    rw [e] at k
    exact ⟨t,k,st⟩

end Dual

namespace Dual

def ObjectTransfer (a : ISA) (s : State) (d : ModuleModel) (l : StackMap)
    (p : Prepared) (i : Ins) (c : Call) (k : Suspended) (tail : List Suspended)
    (arg : Arg) (dst src : W) :=
  HiddenOK a s d.cert.m p.fr i.a c arg dst src ∨
    (SendOK a d.cert.m p.fr i.a arg (s.reg a.fp) s.storage ∧
      Stages l (s.reg a.fp) s.storage arg i.a ∧
      ∀ u, Sent a s u p.fr i.a arg → u.reg a.fp = word k.level.fp →
        CaptureOK a u d.cert.m c arg ∧ ObjectCapture a (l.resumeAt k tail) s u p.fr i.a c arg
          dst.toNat src.toNat (d.cert.m.region arg.ty).size)

structure ObjectCaller (a : ISA) (d : ModuleModel) (f g : Func) (l : StackMap) (q : IR.Config)
    (i : Ins) (p : Prepared) (arg : Arg) (view : EventView) (k : Suspended) (tail : List Suspended)
    (c : Call) (dst src : W) : Prop where
  tag : i.tag = .ret
  value : i.discard = false
  prep : preparedFor d.cert.m f.id = some p
  leaf : p.fr.leaf = false
  plain : (p.calls[q.active.block]?.getD #[])[q.active.index]?.join = none
  unwind : Unwind l [] k tail
  valid : (d.focus g (l.resumeAt k tail)).Valid
  fn : k.caller.fn = g.id
  typed : IR.Typed d.cert.program (resumed q k tail)
  continuation : Continuation d g k c
  bind : k.caller.result = some c.i.d
  size : IR.resultBytes d.cert.program f = some (d.cert.m.region arg.ty).size
  fromReg : q.active.values i.a = some src
  toReg : k.caller.values c.i.d = some dst
  source : ∀ j < (d.cert.m.region arg.ty).size, l.public (src.toNat+j)
  visible : ∀ j < (d.cert.m.region arg.ty).size, (l.resumeAt k tail).public (dst.toNat+j)
  transfer : ∀ s, FrameSimRel a d f l q s view → ObjectTransfer a s d l p i c k tail arg dst src

theorem object_return_run {a d f g l q i p arg view k tail c dst src s}
    (env : Kernel) (checked : Checked d.cert) (rel : FrameSimRel a d f l q s view)
    (run : q.status = .running) (look : IR.lookup d.cert.program q = some (f,i))
    (ok : ObjectCaller a d f g l q i p arg view k tail c dst src) :
    ∃ n t, 0 < n ∧ Run (d.machine a env) n s t ∧
      t.pc = d.base+(d.focus g (l.resumeAt k tail)).here (resumed q k tail) ∧
      t.reg a.fp = word k.level.fp ∧ t.reg a.sp = word k.level.sp ∧
      DataRel (l.resumeAt k tail) k.caller.values
        (blit q.memory dst.toNat src.toNat (d.cert.m.region arg.ty).size)
        q.trace t.storage view a q.mode q.flags := by
  have start : s.pc = d.base+(d.focus f l).here q := by simpa only [Position,run] using rel.position
  simp only [IR.lookup,bind,Option.bind_eq_some,pure,Option.some.injEq,Prod.mk.injEq] at look
  obtain ⟨f₁,fn,b,hb,i₁,hk,ef,ei⟩ := look
  subst f₁ i₁
  obtain ⟨ha,code⟩ := lower_return checked (Array.mem_of_find?_eq_some fn) hb hk ok.prep ok.leaf
    ok.plain ok.tag ok.value d.base rel.valid.bias
  change s.pc = d.base+d.cert.out.rva d.cert.out.index f.id q.active.block q.active.index at start
  rw [← start] at ha code
  obtain ⟨align,post,next⟩ := ok.continuation.code checked (Array.mem_of_find?_eq_some ok.valid.fn)
    rel.valid.bias
  have links : stackLinks l.saved l.level.fp l.parent l.ret l.outer := rel.valid.stack.links
  rw [show l.outer = k::tail from ok.unwind.split,stackLinks] at links
  obtain ⟨vk,addr,bp,ret,_,_⟩ := links
  have rpc : (word k.resumePC).toNat = k.resumePC := Nat.mod_eq_of_lt ok.continuation.fit
  have fp : s.reg a.fp = word l.level.fp := rel.frame run
  have sp : s.reg a.fp+16 = word k.level.sp := by rw [fp,Level.sp,← addr,word,word,BitVec.ofNat_add]; rfl
  have source := fun j hj => rel.data.user _ (ok.source j hj)
  have headers : ∀ (t : State) mem, DataRel l q.active.values mem q.trace t.storage view a q.mode q.flags →
      QuietRead t (s.reg a.fp) (word k.level.fp) ∧ QuietRead t (s.reg a.fp+8) (word k.resumePC) := by
    intro t mem dat
    rw [fp]
    exact ⟨dat.header rel.valid.stack 0 k.level.fp (by decide) (by have := vk.2.2.1; omega) bp,
      by rw [word,← show BitVec.ofNat 64 (l.level.fp+8) = BitVec.ofNat 64 l.level.fp+8 from BitVec.ofNat_add _ 8]
         exact dat.header rel.valid.stack 8 _ (by decide) ok.continuation.fit ret⟩
  rcases ok.transfer s rel with hidden|⟨send,protect,capture⟩
  · obtain ⟨u,chain,st,_⟩ := hidden_send env ha hidden
    have visible := fun j hj => ok.unwind.keep_user rel.valid.stack (ok.visible j hj)
    have data : DataRel l q.active.values (blit q.memory dst.toNat src.toNat (d.cert.m.region arg.ty).size)
        q.trace u.storage view a q.mode q.flags := by
      rw [st]
      refine rel.data.object rel.valid.stack visible
        (fun j hj => (blit_inside _ _ _ hj).trans (source j hj)) (fun _ _ off => blit_outside off) rfl ?_
      intro j lo hi
      change l.level.fp ≤ j+40 at lo
      change j+24 < l.level.fp at hi
      have work : l.work j := by unfold StackMap.work; omega
      have off : j < dst.toNat ∨ dst.toNat+(d.cert.m.region arg.ty).size ≤ j := by
        apply Classical.byContradiction; intro bad
        apply (rel.valid.stack.work_private work).1
        simpa [Nat.add_sub_of_le (show dst.toNat ≤ j by omega)] using visible (j-dst.toNat) (by omega)
      exact (congrArg Option.isSome (blit_outside off)).trans (rel.data.warm j lo hi)
    obtain ⟨parent,lr⟩ := headers u _ data
    rw [← chain.fp] at parent lr
    obtain ⟨n,pre,ep⟩ := chain.split code
    obtain ⟨j,v,pos,r,out⟩ := epilog_run a env (chain.align ha) parent lr ep
    have back := out.pc.trans rpc
    obtain ⟨t,finish,same⟩ := hidden_post env hidden v (by rw [back,align])
    rw [← back] at post
    obtain ⟨count,endRun,_⟩ := finish.run post
    exact ⟨_,t,by omega,steps_append (steps_append pre r) endRun,by rw [finish.pc,back]; exact next,
      finish.fp.trans out.bp,by rw [finish.sp,out.sp,chain.fp]; exact sp,
      by rw [same,out.storage]; exact ok.unwind.data rel.valid.stack data⟩
  · obtain ⟨n,u,t,pos,r,sent,parent,bp',sp',pc,st,_⟩ := return_capture_run a env ha d.cert.m p.fr i.a c arg
      (word k.level.fp) (word k.resumePC) (by rw [rpc]; exact align) send
      (fun z sent => headers z _ (sent.data send protect rel.valid.stack rel.data))
      (fun u su fr => (capture u su fr).1) code (by rw [rpc]; exact post)
    have data := ok.unwind.data rel.valid.stack (sent.data send protect rel.valid.stack rel.data)
    obtain ⟨cap,path⟩ := capture u sent parent
    rw [rpc] at pc
    exact ⟨n,t,pos,r,pc.trans next,bp',sp'.trans sp,by
      rw [st]; exact object_capture sent cap path ok.valid.stack ok.visible source data⟩

theorem nested_object_step {a d f g l q i p arg view k tail c dst src s z}
    (env : Kernel) (checked : Checked d.cert) (rel : FrameSimRel a d f l q s view)
    (run : q.status = .running) (look : IR.lookup d.cert.program q = some (f,i))
    (ok : ObjectCaller a d f g l q i p arg view k tail c dst src)
    (eval : IR.evaluate d.cert.program d.world q f i = some z) :
    ∃ n t, 0 < n ∧ Run (d.machine a env) n s t ∧
      FrameSimRel a d g (l.resumeAt k tail) (IR.commit d.cert.program z) t view := by
  have callers : q.callers = k.caller :: tail.map Suspended.caller := by
    rw [show q.callers = l.outer.map Suspended.caller from rel.live.callers,
      show l.outer = k::tail from ok.unwind.split]; rfl
  have no : i.helper f = none := by rw [Ins.helper,ok.tag]
  simp only [IR.evaluate,no,ok.tag,IR.leave,callers,ok.bind,ok.size,ok.fromReg,ok.toReg,ok.value,
    Bool.false_eq_true,if_false,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at eval
  obtain ⟨_,_,_,rfl,_,rfl,rfl⟩ := eval
  obtain ⟨n,t,pos,r,pc,fp,sp,data⟩ := object_return_run env checked rel run look ok
  let u := {resumed q k tail with memory := blit q.memory dst.toNat src.toNat (d.cert.m.region arg.ty).size}
  have eq : IR.commit d.cert.program u = u := by
    have same : (fun r => (u.active.values r).map (zext (IR.width d.cert.program u r))) = u.active.values := by
      funext r
      cases hv : u.active.values r with
      | none => rfl
      | some x => rw [Option.map,zext_same (show x.toNat < 2^(IR.width d.cert.program u r) from ok.typed _ _ hv)]
    simp only [IR.commit,same]
  change ∃ n t, 0 < n ∧ Run _ n _ t ∧ FrameSimRel _ _ _ _ (IR.commit d.cert.program u) t _
  rw [eq]
  refine ⟨n,t,pos,r,ok.valid,⟨ok.fn,rfl,rfl⟩,ok.typed,data,?_,fun _ => fp,fun _ => sp⟩
  simp only [Position,show u.status = .running from run]; exact pc

end Dual
