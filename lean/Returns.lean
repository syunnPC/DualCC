-- SPDX-License-Identifier: Apache-2.0
import Push

namespace Dual

theorem result_project (m : Module) (p : Plan) (r : Nat) (discard ret : Bool) :
    project p.cur.arm (resultTransfer m p r discard ret) = resultTransfer m p r discard ret := by
  have same (a : Bool) (ps : Code) : project a (project a ps) = project a ps := by
    apply List.filter_eq_self.mpr
    exact fun _ hp => (List.mem_filter.mp hp).2
  unfold resultTransfer
  split <;> repeat' first | split | apply same | rfl

def sendCode (m : Module) (fr : Frame) (r : Nat) :=
  resultTransfer m fr.x r false true ++ resultTransfer m fr.a r false true

def returnImage (fp : W) (st : Storage) (r : Nat) (arg : Arg) :=
  (resultMoves arg r true).foldl (Move.eval fp) st

def secondary (a : ISA) := if a.arm then 1 else 2

structure SendOK (a : ISA) (m : Module) (fr : Frame) (r : Nat) (arg : Arg)
    (fp : W) (st : Storage) : Prop where
  x : fr.x.cur.arm = false
  arm : fr.a.cur.arm = true
  result : (activePlan a fr.x fr.a).result = some arg
  direct : arg.indirect = false
  skip : a = .arm64 → SafeX (resultTransfer m fr.x r false true)
  safe : Move.SafeList fp st (resultMoves arg r true)
  order : RegCell.Ordered a (resultRegs (activePlan a fr.x fr.a).cur arg true)
  access : ∀ c ∈ resultRegs (activePlan a fr.x fr.a).cur arg true,
    RegCell.Access a fp (returnImage fp st r arg) false c
  lanes : ∀ c ∈ resultRegs (activePlan a fr.x fr.a).cur arg true,
    c.vec = true ∨ c.reg = 0 ∨ c.reg = secondary a

def Sent (a : ISA) (s t : State) (fr : Frame) (r : Nat) (arg : Arg) :=
  t.storage.plain = (returnImage (s.reg a.fp) s.storage r arg).plain ∧
    ∀ c ∈ resultRegs (activePlan a fr.x fr.a).cur arg true,
      c.read (s.reg a.fp) (returnImage (s.reg a.fp) s.storage r arg).mem = some (c.value t)

theorem send_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (m : Module) (fr : Frame) (r : Nat) (arg : Arg)
    (ok : SendOK a m fr r arg (s.reg a.fp) s.storage) :
    ∃ t, Chain a env s (sendCode m fr r) t ∧ Sent a s t fr r arg := by
  cases a with
  | amd64 =>
    obtain ⟨u,k,st,vals⟩ := return_lanes_run .amd64 env s ha m fr.x r arg ok.result ok.x
      ok.direct ok.safe ok.order ok.access
    obtain ⟨t,g,z,reg⟩ := skip_abi .amd64 env u (k.align ha) (resultTransfer m fr.a r false true)
      (by have e := result_project m fr.a r false true; rw [ok.arm] at e; exact e) (by nofun)
    refine ⟨t,k.append g,(congrArg Storage.plain z).trans st,?_⟩
    intro c hc
    apply Eq.trans (vals c hc)
    have vec : t.vec = u.vec := congrArg Storage.vec z
    simp only [RegCell.value,vec]
    rcases ok.lanes c hc with h|h|h
    · rw [h]; rfl
    · rw [h,reg 0 (by decide)]
    · rw [h,reg _ (by decide)]
  | arm64 =>
    let code := resultTransfer m fr.x r false true
    have e : project false code = code := by
      have h := result_project m fr.x r false true; rw [ok.x] at h; exact h
    obtain ⟨u,k,st,_⟩ := project_other .arm64 env s ha code ok.skip
    change Chain _ _ _ (project false code) _ at k
    rw [e] at k
    obtain ⟨t,g,z,vals⟩ := return_lanes_run .arm64 env u (k.align ha) m fr.a r arg ok.result ok.arm
      ok.direct (by rw [k.fp,st]; exact ok.safe) ok.order (by rw [k.fp,st]; exact ok.access)
    rw [k.fp,st] at z vals
    exact ⟨t,k.append g,z,vals⟩

theorem Sent.epilog {a m fr r arg s t u fp parent link}
    (h : Sent a s t fr r arg) (ok : SendOK a m fr r arg (s.reg a.fp) s.storage)
    (ret : Returned a t u fp parent link) : Sent a s u fr r arg := by
  refine ⟨(congrArg Storage.plain ret.storage).trans h.1,?_⟩
  intro c hc
  apply Eq.trans (h.2 c hc)
  have vec : u.vec = t.vec := congrArg Storage.vec ret.storage
  simp only [RegCell.value,vec]
  rcases ok.lanes c hc with e|e|e
  · rw [e]; rfl
  · rw [e,ret.value]
  · rw [e,secondary,ret.secondary]

theorem lower_return {cert : Certificate} (checked : Checked cert) {f : Func} (fn : f ∈ cert.program.funcs)
    {block b k i} (hb : f.blocks[b]? = some block) (hk : block[k]? = some i)
    {p : Prepared} (prep : preparedFor cert.m f.id = some p) (leaf : p.fr.leaf = false)
    (plain : (p.calls[b]?.getD #[])[k]?.join = none) (tag : i.tag = .ret) (value : i.discard = false)
    (base : Nat) (bias : base%4 = 0) :
    let pc := base+cert.out.rva cert.out.index f.id b k
    pc%4 = 0 ∧ At (cert.rom base) pc (raw (sendCode cert.m p.fr i.a ++ epilog)) := by
  obtain ⟨s,src⟩ := lower_coverage checked.lower fn hb hk
  obtain ⟨_,ps,hp,body,eq⟩ := src.code
  cases Option.some.inj (hp.symm.trans prep)
  have off : bodyTemplate cert.m f i = false := by simp [bodyTemplate,tag,value]
  have sel : ∃ g, (select cert.m {p.fr with f} block b k i none).toOption = some [g] ∧
      g.frags = [.fixed (sendCode cert.m p.fr i.a ++ epilog)] := by
    simp only [select,tag,value,leaf,Bool.false_and,Bool.false_eq_true,if_false,sendCode,
      Except.toOption,pure,Except.pure]
    exact ⟨_,rfl,rfl⟩
  obtain ⟨g,choice,frags⟩ := sel
  simp only [resolvedBody,off,Bool.false_eq_true,if_false,plain,choice,bind,Option.bind,frags,
    resolveCode,encodeFrag,pure,List.append_nil,Option.some.injEq] at body
  have code := site_loaded checked.layout src.member base
  have al := (layout_exact checked.layout src.member).1
  rw [eq,← body] at code
  dsimp only
  rw [← src.pc]
  exact ⟨by rw [Nat.add_mod,bias,al],code⟩

end Dual

namespace Dual

def captureResult (a : ISA) (s : State) (c : Call) (arg : Arg) :=
  (resultMoves arg c.i.d false).foldl (Move.eval (s.reg a.fp)) (captureImage a s (c.active a) arg)

structure CaptureOK (a : ISA) (s : State) (m : Module) (c : Call) (arg : Arg) : Prop where
  x : c.x.cur.arm = false
  arm : c.a.cur.arm = true
  result : (c.active a).result = some arg
  direct : arg.indirect = false
  used : c.i.discard = false
  skip : a = .arm64 → SafeX (resultTransfer m c.x c.i.d false false)
  distinct : (resultRegs (c.active a).cur arg false).Pairwise RegCell.other
  access : ∀ j ∈ resultRegs (c.active a).cur arg false, RegCell.Access a (s.reg a.fp) s.storage true j
  registers : ∀ j ∈ resultRegs (c.active a).cur arg false,
    j.vec = true ∨ j.reg ∈ abiLive a
  safe : Move.SafeList (s.reg a.fp) (captureImage a s (c.active a) arg) (resultMoves arg c.i.d false)

theorem capture_run_both (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (m : Module) (c : Call) (arg : Arg) (ok : CaptureOK a s m c arg) :
    ∃ t, Chain a env s (afterCall m c) t ∧ t.storage = captureResult a s c arg := by
  rw [afterCall,ok.used]
  cases a with
  | arm64 =>
    obtain ⟨u,k,st⟩ := capture_lanes_run .arm64 env s ha m c.a _ arg ok.result ok.arm
      ok.direct ok.distinct ok.access ok.safe
    let code := resultTransfer m c.x c.i.d false false
    obtain ⟨t,j,out,_⟩ := project_other .arm64 env u (k.align ha) code ok.skip
    have eq := result_project m c.x c.i.d false false
    rw [ok.x] at eq
    change Chain _ _ _ (project false (resultTransfer m c.x c.i.d false false)) _ at j
    rw [eq] at j
    exact ⟨t,k.append j,out.trans st⟩
  | amd64 =>
    obtain ⟨u,k,st,reg⟩ := skip_abi .amd64 env s ha (resultTransfer m c.a c.i.d false false)
      (by have h := result_project m c.a c.i.d false false; rw [ok.arm] at h; exact h) (by nofun)
    have image : captureImage .amd64 u c.x arg = captureImage .amd64 s c.x arg := by
      have mem : u.mem = s.mem := congrArg Storage.mem st
      have vec : u.vec = s.vec := congrArg Storage.vec st
      rw [captureImage,captureImage,k.fp,mem,st]
      congr 1
      apply RegCell.fold_same
      intro j hj m'
      have same : j.value (savePrimary .amd64 u) = j.value (savePrimary .amd64 s) := by
        simp only [RegCell.value,savePrimary,ISA.arm,Bool.false_eq_true,if_false,State.put,vec,
          reg 0 (by decide)]
        rcases ok.registers j hj with v|gp
        · rw [v]; rfl
        · rw [reg _ gp]
      rw [RegCell.store,RegCell.store,same]
    obtain ⟨t,g,out⟩ := capture_lanes_run .amd64 env u (k.align ha) m c.x _ arg ok.result ok.x
      ok.direct ok.distinct (by rw [k.fp,st]; exact ok.access) (by rw [k.fp,image]; exact ok.safe)
    rw [k.fp,image] at out
    exact ⟨t,k.append g,out⟩

def capturedReg (a : ISA) (j : RegCell) :=
  if !a.arm && !j.vec && j.reg == 11 then 0 else j.reg

theorem capture_value {a : ISA} {j k : RegCell} (s : State)
    (vec : j.vec = k.vec) (reg : capturedReg a j = k.reg) :
    j.value (savePrimary a s) = k.value s := by
  rw [RegCell.value,RegCell.value,← vec,← reg]
  cases a <;> cases v : j.vec <;> simp [savePrimary,ISA.arm,capturedReg,v,State.put] <;> split <;> rfl

-- This route can cross distinct caller and callee frame pointers. A byte is
-- first staged in a return cell, then stored from the ABI lane by the caller.
structure ResultRoute (a : ISA) (s u : State) (fr : Frame) (r : Nat) (c : Call) (arg : Arg)
    (src dst : Nat) : Prop where
  path : ∃ p j i k,
    Move.traceByte (u.reg a.fp) (captureImage a u (c.active a) arg) (resultMoves arg c.i.d false) dst =
      .addr p ∧
    RegCell.Writes (u.reg a.fp) (resultRegs (c.active a).cur arg false) p j i ∧
    k ∈ resultRegs (activePlan a fr.x fr.a).cur arg true ∧
    j.vec = k.vec ∧ capturedReg a j = k.reg ∧
    Move.traceByte (s.reg a.fp) s.storage (resultMoves arg r true) ((cell (s.reg a.fp) k.off).toNat+i) =
      .addr src

theorem result_byte {a s u fr r c arg src dst} (sent : Sent a s u fr r arg)
    (route : ResultRoute a s u fr r c arg src dst) : (captureResult a u c arg).mem dst = s.mem src := by
  obtain ⟨p,j,i,k,origin,stored,lane,vec,reg,path⟩ := route.path
  have lt : i < k.width := by
    rw [← show j.width = k.width by simp only [RegCell.width,vec]]
    exact stored.2.1
  have value := readLE_byte (sent.2 k lane) lt
  unfold returnImage at value
  rw [Move.trace_exact,path,Move.byte] at value
  rw [captureResult,Move.trace_exact,origin,Move.byte]
  exact (stored.byte (savePrimary a u) u.mem).trans (by rw [capture_value u vec reg]; exact value.symm)

theorem return_capture_run (a : ISA) (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    (m : Module) (fr : Frame) (r : Nat) (c : Call) (arg : Arg)
    (parent link : W) (aligned : link.toNat%4 = 0)
    (send : SendOK a m fr r arg (s.reg a.fp) s.storage)
    (header : ∀ t, Sent a s t fr r arg →
      QuietRead t (s.reg a.fp) parent ∧ QuietRead t (s.reg a.fp+8) link)
    (ok : ∀ u, Sent a s u fr r arg → u.reg a.fp = parent → CaptureOK a u m c arg)
    (code : At rom s.pc (raw (sendCode m fr r ++ epilog)))
    (post : At rom link.toNat (raw (afterCall m c))) :
    ∃ n u t, 0 < n ∧ Run (a.machine env rom) n s t ∧ Sent a s u fr r arg ∧
      u.reg a.fp = parent ∧ t.reg a.fp = parent ∧ t.reg a.sp = s.reg a.fp+16 ∧
      t.pc = link.toNat+(raw (afterCall m c)).length ∧ t.storage = captureResult a u c arg ∧
      ∀ src dst, ResultRoute a s u fr r c arg src dst → t.mem dst = s.mem src := by
  obtain ⟨z,k,vals⟩ := send_run a env s ha m fr r arg send
  obtain ⟨n,run,last⟩ := k.split code
  obtain ⟨fp,ret⟩ := header z vals
  rw [← k.fp] at fp ret
  obtain ⟨j,u,pos,g,back⟩ := epilog_run a env (k.align ha) fp ret last
  have sent := vals.epilog send back
  obtain ⟨t,l,out⟩ := capture_run_both a env u (back.pc.symm ▸ aligned) m c arg (ok u sent back.bp)
  rw [← back.pc] at post
  obtain ⟨count,endRun,_⟩ := l.run post
  exact ⟨_,u,t,by omega,steps_append (steps_append run g) endRun,sent,back.bp,l.fp.trans back.bp,
    by rw [l.sp,back.sp,k.fp],by rw [l.pc,back.pc],out,fun src dst route =>
      (congrFun (congrArg Storage.mem out) dst).trans (result_byte sent route)⟩

end Dual
