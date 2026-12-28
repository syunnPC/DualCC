-- SPDX-License-Identifier: Apache-2.0
import Returns

namespace Dual

theorem Move.nonmem (fp : W) (ops : List Move) (st : Storage) :
    ops.foldl (eval fp) st = {st with mem := (ops.foldl (eval fp) st).mem} := by
  induction ops generalizing st with
  | nil => rfl
  | cons op ops ih => exact ih (eval fp st op)

theorem Move.warm {fp : W} {ops : List Move} {st : Storage} {l : StackMap}
    (safe : SafeList fp st ops) (warm : Warm l st.mem) : Warm l (ops.foldl (eval fp) st).mem := by
  induction ops generalizing st with
  | nil => exact warm
  | cons op ops ih =>
    obtain ⟨head,tail⟩ := safe
    apply ih tail
    cases op with
    | zero d => exact warm.write _ _ _
    | address off a =>
      simp only [eval]
      exact warm.write (cell fp (-8)).toNat 8 (largeBase fp off a).toNat
    | copy d di off e si delta n =>
      intro j lo hi
      simp only [eval,blit]
      split
      · exact head.2.2.2.2.1 _ (by omega)
      · exact warm j lo hi

theorem DataRel.plain {l v mem tr st view a mode flags} :
    DataRel l v mem tr st.plain view a mode flags ↔ DataRel l v mem tr st view a mode flags := by
  constructor <;> intro h <;> exact ⟨h.slots,h.user,h.pinned,h.trace,h.rd,h.wr,h.obs,
    ⟨h.fp.mode_eq,h.fp.flags_eq,h.fp.reserved⟩,h.warm⟩

theorem DataRel.header {l v mem tr view a mode flags} {s : State}
    (h : DataRel l v mem tr s.storage view a mode flags) (valid : l.Valid)
    (off val : Nat) (limit : off+8 ≤ 16) (fit : val < 2^64)
    (rd : readLE l.saved (l.level.fp+off) 8 = some val) :
    QuietRead s (word (l.level.fp+off)) (word val) := by
  have hi := valid.level.2.2.1
  have addr : (word (l.level.fp+off)).toNat = l.level.fp+off := Nat.mod_eq_of_lt (by omega)
  unfold QuietRead Storage.valid
  rw [addr]
  refine ⟨⟨by omega,?_,?_⟩,?_⟩
  · intro j hj
    rw [h.rd,Nat.add_assoc]
    exact (valid.header _ (by omega)).1
  · intro _
    rw [show (word val).toNat = val from Nat.mod_eq_of_lt fit,← rd]
    apply readLE_ext
    intro j lo high
    exact h.pinned _ (.inl (.inl ⟨by omega,by omega⟩))
  · change s.storage.obs _ = _
    rw [h.obs]
    exact (valid.header _ (by omega)).2

def Stages (l : StackMap) (fp : W) (st : Storage) (arg : Arg) (r : Nat) :=
  ∀ p, ¬l.work p → Move.traceByte fp st (resultMoves arg r true) p = .addr p

theorem Sent.data {a m fr r arg s t l v mem tr view mode flags}
    (sent : Sent a s t fr r arg) (ok : SendOK a m fr r arg (s.reg a.fp) s.storage)
    (protect : Stages l (s.reg a.fp) s.storage arg r) (valid : l.Valid)
    (h : DataRel l v mem tr s.storage view a mode flags) :
    DataRel l v mem tr t.storage view a mode flags := by
  rw [← DataRel.plain,sent.1,DataRel.plain]
  apply h.scratch valid
  refine ⟨?_,Move.nonmem _ _ _,Move.warm ok.safe⟩
  intro p hp
  rw [returnImage,Move.trace_exact,protect p hp]
  rfl

theorem capture_warm {a s m c arg l} (ok : CaptureOK a s m c arg)
    (h : Warm l s.mem) : Warm l (captureResult a s c arg).mem := by
  apply Move.warm ok.safe
  suffices ∀ (cs : List RegCell) (mem : Memory), Warm l mem →
      Warm l (cs.foldl (RegCell.store (s.reg a.fp) (savePrimary a s)) mem) from this _ _ h
  intro cs
  induction cs with
  | nil => exact fun _ e => e
  | cons j cs ih => exact fun mem e => ih _ (e.write _ _ _)

structure Captures (a : ISA) (l : StackMap) (s u : State) (fr : Frame)
    (r : Nat) (c : Call) (arg : Arg) (x : W) : Prop where
  bytes : ∀ i < 8, let p := (l.level.slotAddr c.i.d).toNat+i
    ResultRoute a s u fr r c arg ((cell (s.reg a.fp) (slot r)).toNat+i) p ∨
      (Move.traceByte (u.reg a.fp) (captureImage a u (c.active a) arg) (resultMoves arg c.i.d false) p =
        .literal 0 ∧ x.toNat < 256^i)
  protect : ∀ p, ¬l.work p → Outside p (l.level.slotAddr c.i.d) →
    Move.traceByte (u.reg a.fp) (captureImage a u (c.active a) arg) (resultMoves arg c.i.d false) p =
      .addr p ∧ ∀ j ∈ resultRegs (c.active a).cur arg false, RegCell.misses (u.reg a.fp) p j

theorem captured_data {a l s u fr r c arg x v mem tr view mode flags m}
    (sent : Sent a s u fr r arg) (src : QuietRead s (cell (s.reg a.fp) (slot r)) x)
    (ok : CaptureOK a u m c arg) (route : Captures a l s u fr r c arg x)
    (valid : l.Valid) (bound : c.i.d < l.level.count)
    (h : DataRel l v mem tr u.storage view a mode flags) :
    DataRel l (putValue v c.i.d x) mem tr (captureResult a u c arg) view a mode flags := by
  let p := (l.level.slotAddr c.i.d).toNat
  have quiet : u.storage.obs p = false := by
    rw [h.obs]; exact (valid.slots _ bound 0 (by decide)).2.2
  apply (h.write valid bound x).scratch valid
  refine ⟨?_,?_,fun _ => capture_warm ok h.warm⟩
  · intro j hj
    change (captureResult a u c arg).mem j = writeLE u.mem p 8 x.toNat j
    rw [writeLE]
    split
    · rename_i inside
      have small : j-p < 8 := by omega
      have pos : (l.level.slotAddr c.i.d).toNat+(j-p) = j := Nat.add_sub_of_le inside.1
      rcases route.bytes (j-p) small with path|⟨pad,zero⟩
      · rw [pos] at path
        exact (result_byte sent path).trans (readLE_byte (src.1.2.2 rfl) small)
      · rw [pos] at pad
        rw [captureResult,Move.trace_exact,pad,Nat.div_eq_of_lt zero]; rfl
    · rename_i off
      obtain ⟨path,out⟩ := route.protect j hj (by change j < p ∨ p+8 ≤ j; omega)
      rw [captureResult,Move.trace_exact,path,Move.byte]
      exact RegCell.unchanged _ _ _ out
  · have eq := Move.nonmem (u.reg a.fp) (resultMoves arg c.i.d false) (captureImage a u (c.active a) arg)
    change u.storage.obs (l.level.slotAddr c.i.d).toNat = false at quiet
    simp only [Storage.after,quiet,Bool.false_eq_true,if_false,if_true]
    exact eq

end Dual

namespace Dual

structure ReturnSite (a : ISA) (d : ModuleModel) (f : Func) (l : StackMap) (q : IR.Config)
    (i : Ins) (p : Prepared) (arg : Arg) (view : EventView) : Prop where
  tag : i.tag = .ret
  value : i.discard = false
  prep : preparedFor d.cert.m f.id = some p
  leaf : p.fr.leaf = false
  plain : (p.calls[q.active.block]?.getD #[])[q.active.index]?.join = none
  ok : ∀ s, FrameSimRel a d f l q s view → SendOK a d.cert.m p.fr i.a arg (s.reg a.fp) s.storage ∧
    Stages l (s.reg a.fp) s.storage arg i.a

theorem ReturnSite.code {a d f l q i p arg view s}
    (site : ReturnSite a d f l q i p arg view) (checked : Checked d.cert)
    (rel : FrameSimRel a d f l q s view) (run : q.status = .running)
    (look : IR.lookup d.cert.program q = some (f,i)) :
    s.pc%4 = 0 ∧ At (d.cert.rom d.base) s.pc (raw (sendCode d.cert.m p.fr i.a ++ epilog)) := by
  have start : s.pc = d.base+(d.focus f l).here q := by simpa only [Position,run] using rel.position
  simp only [IR.lookup,bind,Option.bind_eq_some,pure,Option.some.injEq,Prod.mk.injEq] at look
  obtain ⟨_,fn,b,hb,_,hk,rfl,rfl⟩ := look
  rw [start]
  exact lower_return checked (Array.mem_of_find?_eq_some fn) hb hk site.prep site.leaf site.plain
    site.tag site.value d.base rel.valid.bias

structure Continuation (d : ModuleModel) (g : Func) (k : Suspended) (c : Call) : Prop where
  pos : ∃ b index i p,
    g.blocks[k.caller.block]? = some b ∧ b[index]? = some i ∧ k.caller.index = index+1 ∧
    preparedFor d.cert.m g.id = some p ∧ (p.calls[k.caller.block]?.getD #[])[index]?.join = some c ∧
    bodyTemplate d.cert.m g i = false ∧ i.terminal = false ∧
    k.resumePC = returnPC d.cert.out.link d.base
      (d.cert.out.rva d.cert.out.index g.id k.caller.block index) p.fr.depth c
  localFn : c.i.tag ≠ .icall → d.cert.m.imported c.i.a = false ∧ (d.cert.out.link.sym c.i.a).len ≠ 0
  fit : k.resumePC < 2^64

theorem Continuation.code {d g k c} (h : Continuation d g k c)
    (checked : Checked d.cert) (fn : g ∈ d.cert.program.funcs) (bias : d.base%4 = 0) :
    k.resumePC%4 = 0 ∧ At (d.cert.rom d.base) k.resumePC (raw (afterCall d.cert.m c)) ∧
      k.resumePC+(raw (afterCall d.cert.m c)).length =
        d.base+d.cert.out.rva d.cert.out.index g.id k.caller.block k.caller.index := by
  obtain ⟨b,index,i,p,hb,hk,idx,prep,call,body,term,link⟩ := h.pos
  obtain ⟨site,next⟩ := lower_call checked.lower checked.layout fn hb hk prep call body h.localFn d.base bias
  rw [link,returnPC]
  exact ⟨by rw [Nat.add_mod,site.align,raw_aligned],site.suffix,by rw [idx,next term]; omega⟩

structure ResultCaller (a : ISA) (d : ModuleModel) (f g : Func) (l : StackMap) (q : IR.Config)
    (i : Ins) (p : Prepared) (arg : Arg) (view : EventView) (k : Suspended) (tail : List Suspended)
    (c : Call) (x : W) : Prop extends ReturnSite a d f l q i p arg view where
  unwind : Unwind l [] k tail
  valid : (d.focus g (l.resumeAt k tail)).Valid
  fn : k.caller.fn = g.id
  typed : IR.Typed d.cert.program (resumed q k tail)
  continuation : Continuation d g k c
  bind : k.caller.result = some c.i.d
  scalar : IR.resultBytes d.cert.program f = none
  dest : c.i.d < k.level.count
  val : q.active.values i.a = some x
  bound : x.toNat < 2^((g.reg c.i.d).width*8)
  capture : ∀ s, FrameSimRel a d f l q s view → ∀ u, Sent a s u p.fr i.a arg →
    u.reg a.fp = word k.level.fp → CaptureOK a u d.cert.m c arg ∧
      Captures a (l.resumeAt k tail) s u p.fr i.a c arg x

theorem nested_result_step {a d f g l q i p arg view k tail c x s z}
    (env : Kernel) (checked : Checked d.cert) (rel : FrameSimRel a d f l q s view)
    (run : q.status = .running) (look : IR.lookup d.cert.program q = some (f,i))
    (ok : ResultCaller a d f g l q i p arg view k tail c x)
    (step : IR.Step d.cert.program d.world q (IR.commit d.cert.program z))
    (eval : IR.evaluate d.cert.program d.world q f i = some z) :
    ∃ n t, 0 < n ∧ Run (d.machine a env) n s t ∧
      FrameSimRel a d g (l.resumeAt k tail) (IR.commit d.cert.program z) t view := by
  have outer : l.outer = k::tail := ok.unwind.split
  have callers : q.callers = k.caller :: tail.map Suspended.caller := by
    rw [show q.callers = l.outer.map Suspended.caller from rel.live.callers,outer]; rfl
  have no : i.helper f = none := by rw [Ins.helper,ok.tag]
  simp only [IR.evaluate,no,ok.tag,IR.leave,callers,ok.bind,ok.scalar,ok.value,ok.val,Bool.false_eq_true,
    if_false,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at eval
  obtain ⟨_,_,_,rfl,rfl⟩ := eval
  obtain ⟨ha,code⟩ := ok.code checked rel run look
  obtain ⟨send,privateRead⟩ := ok.ok s rel
  obtain ⟨align,post,next⟩ := ok.continuation.code checked (Array.mem_of_find?_eq_some ok.valid.fn)
    rel.valid.bias
  have links : stackLinks l.saved l.level.fp l.parent l.ret l.outer := rel.valid.stack.links
  rw [outer,stackLinks] at links
  obtain ⟨vk,addr,bp,ret,_,_⟩ := links
  have rpc : (word k.resumePC).toNat = k.resumePC := Nat.mod_eq_of_lt ok.continuation.fit
  have fp : s.reg a.fp = word l.level.fp := rel.frame run
  have headers : ∀ t, Sent a s t p.fr i.a arg →
      QuietRead t (s.reg a.fp) (word k.level.fp) ∧ QuietRead t (s.reg a.fp+8) (word k.resumePC) := by
    intro t sent
    have dat := sent.data send privateRead rel.valid.stack rel.data
    rw [fp]
    exact ⟨dat.header rel.valid.stack 0 k.level.fp (by decide) (by have := vk.2.2.1; omega) bp,
      by rw [word,← show BitVec.ofNat 64 (l.level.fp+8) = BitVec.ofNat 64 l.level.fp+8 from BitVec.ofNat_add _ 8]
         exact dat.header rel.valid.stack 8 _ (by decide) ok.continuation.fit ret⟩
  obtain ⟨n,u,t,pos,r,sent,parent,bp',sp,pc,st,_⟩ := return_capture_run a env ha d.cert.m p.fr i.a c arg
    (word k.level.fp) (word k.resumePC) (by rw [rpc]; exact align) send headers
    (fun u su fr => (ok.capture s rel u su fr).1) code (by rw [rpc]; exact post)
  have data := ok.unwind.data rel.valid.stack (sent.data send privateRead rel.valid.stack rel.data)
  obtain ⟨cap,path⟩ := ok.capture s rel u sent parent
  have result := captured_data sent (rel.read run ok.val) cap path ok.valid.stack ok.dest data
  have values : (IR.commit d.cert.program (IR.update (resumed q k tail) c.i.d x)).active.values =
      putValue k.caller.values c.i.d x := by
    have h := commit_resumed ok.valid (q := resumed q k tail) ok.fn ok.typed k.caller.block c.i.d x
    exact h.trans (congrArg (putValue k.caller.values c.i.d) (zext_same ok.bound))
  refine ⟨n,t,pos,r,ok.valid,⟨ok.fn,rfl,rfl⟩,IR.ir_preservation step,?_,?_,fun _ => bp',?_⟩
  · rw [st]
    change DataRel _ (IR.commit d.cert.program (IR.update (resumed q k tail) c.i.d x)).active.values _ _ _ _ _ _ _
    rw [values]; exact result
  · have running : (IR.commit d.cert.program (IR.update (resumed q k tail) c.i.d x)).status = .running := run
    change Position _ _ (IR.commit d.cert.program (IR.update (resumed q k tail) c.i.d x)) _
    simp only [Position,running]
    rw [rpc] at pc; exact pc.trans next
  · intro _
    rw [sp,fp]
    change word l.level.fp + 16 = word (k.level.fp-k.level.depth)
    rw [← addr,word,word,BitVec.ofNat_add]; rfl

end Dual

namespace Dual

structure PrimaryResult (a : ISA) (d : ModuleModel) (f : Func) (l : StackMap) (q : IR.Config)
    (i : Ins) (p : Prepared) (arg : Arg) (view : EventView) (x : W) : Prop extends
    ReturnSite a d f l q i p arg view where
  empty : l.outer = []
  parent : l.parent < 2^64
  ret : l.ret < 2^64
  val : q.active.values i.a = some x
  lane : ∃ off, RegCell.mk false 0 off ∈ resultRegs (activePlan a p.fr.x p.fr.a).cur arg true ∧
    ∀ s, FrameSimRel a d f l q s view → ∀ j < 8, ∃ src,
      Move.traceByte (s.reg a.fp) s.storage (resultMoves arg i.a true)
        ((cell (s.reg a.fp) off).toNat+j) = src ∧ SourceByte l q src (slotByte x j)

theorem top_result_step {a d f l q i p arg view x s z}
    (env : Kernel) (checked : Checked d.cert) (rel : FrameSimRel a d f l q s view)
    (running : q.status = .running) (look : IR.lookup d.cert.program q = some (f,i))
    (ok : PrimaryResult a d f l q i p arg view x)
    (eval : IR.evaluate d.cert.program d.world q f i = some z) :
    ∃ n t, 0 < n ∧ Run (d.machine a env) n s t ∧
      FrameSimRel a d f l (IR.commit d.cert.program z) t view ∧ t.reg 0 = x := by
  have callers : q.callers = [] := by
    rw [show q.callers = l.outer.map Suspended.caller from rel.live.callers,ok.empty]; rfl
  have no : i.helper f = none := by rw [Ins.helper,ok.tag]
  simp only [IR.evaluate,no,ok.tag,IR.leave,callers,ok.value,ok.val,Bool.false_eq_true,
    if_false,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at eval
  obtain ⟨_,_,rfl⟩ := eval
  obtain ⟨ha,code⟩ := ok.code checked rel running look
  obtain ⟨send,protect⟩ := ok.ok s rel
  obtain ⟨u,k,sent⟩ := send_run a env s ha d.cert.m p.fr i.a arg send
  have data := sent.data send protect rel.valid.stack rel.data
  have links : stackLinks l.saved l.level.fp l.parent l.ret l.outer := rel.valid.stack.links
  rw [ok.empty,stackLinks] at links
  have frame : u.reg a.fp = word l.level.fp := k.fp.trans (rel.frame running)
  have fp := data.header rel.valid.stack 0 _ (by decide) ok.parent links.1
  have lr := data.header rel.valid.stack 8 _ (by decide) ok.ret links.2
  rw [Nat.add_zero,← frame] at fp
  rw [word,BitVec.ofNat_add,← show u.reg a.fp = BitVec.ofNat 64 l.level.fp from frame] at lr
  obtain ⟨n,run,tail⟩ := k.split code
  obtain ⟨j,t,pos,r,out⟩ := epilog_run a env (k.align ha) fp lr tail
  obtain ⟨off,lane,route⟩ := ok.lane
  have val : t.reg 0 = x := by
    rw [out.value]
    apply BitVec.eq_of_toNat_eq
    apply Option.some.inj
    refine (sent.2 _ lane).symm.trans (slot_bytes ?_)
    intro i hi
    obtain ⟨src,path,value⟩ := route s rel i hi
    rw [returnImage,Move.trace_exact,path]
    exact value.value (mem := l.saved) rel.data
  erw [← callers,rel.commit (u := {q with status := .returned (some x)}) rfl rfl]
  exact ⟨_,t,by omega,steps_append run r,⟨rel.valid,⟨rel.live.fn,rel.live.locals,rel.live.callers⟩,
    rel.typed,by rw [out.storage]; exact data,
    ⟨out.pc.trans (Nat.mod_eq_of_lt ok.ret),out.bp,by rw [out.sp,frame]; rfl,
      fun _ eq => by cases eq; exact val⟩,by nofun,by nofun⟩,val⟩

end Dual
