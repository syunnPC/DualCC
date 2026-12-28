-- SPDX-License-Identifier: Apache-2.0
import Enter

namespace Dual

def callArgs (depth : Nat) (c : Call) :=
  (outgoing depth c.x c.i ++ outgoing depth c.a c.i) ++ (registers c.x c.i ++ registers c.a c.i)

def Call.active (c : Call) (a : ISA) := activePlan a c.x c.a

structure RegisterOK (a : ISA) (fp : W) (st : Storage) (c : Call) : Prop where
  order : RegCell.Ordered a (registerCells (c.active a) c.i)
  access : ∀ j ∈ registerCells (c.active a) c.i, RegCell.Access a fp st false j
  count : !(c.active a).cur.arm && !(c.active a).cur.win && (c.active a).cur.variadic →
    (c.active a).cur.fp ≤ 8
  reserve : a = .amd64 → ∀ j ∈ registerCells (c.active a) c.i, j.vec = false → j.reg ≠ 0
  skip : a = .arm64 → ∀ p ∈ registers c.x c.i, accepts (abiLive .arm64) p = true

def LoadedRegs (a : ISA) (fp : W) (mem : Memory) (c : Call) (t : State) :=
  let p := c.active a
  (∀ j ∈ registerCells p c.i, j.read fp mem = some (j.value t)) ∧
  (!p.cur.arm && !p.cur.win && p.cur.variadic → t.reg 0 = word p.cur.fp)

theorem registers_project (p : Plan) (i : Ins) :
    project p.cur.arm (registers p i) = registers p i := by
  rw [registers,project_append,reg_project]
  split
  · rename_i h
    have x : p.cur.arm = false := by simp at h; exact h.1.1
    have fam (n : Nat) : (x86 n).family = "X" := by
      unfold x86; split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
    simp [x,project,fam]
  · rfl

theorem register_pair (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (c : Call)
    (hx : c.x.cur.arm = false) (hy : c.a.cur.arm = true)
    (ok : RegisterOK a (s.reg a.fp) s.storage c) :
    ∃ t, Chain a env s (registers c.x c.i ++ registers c.a c.i) t ∧
      t.storage.plain = s.storage.plain ∧ LoadedRegs a (s.reg a.fp) s.mem c t := by
  cases a with
  | amd64 =>
    obtain ⟨u,k,st,vals,al⟩ := registers_run .amd64 env s ha _ _ hx ok.order ok.access ok.count ok.reserve
    obtain ⟨t,g,z,reg⟩ := skip_abi .amd64 env u (k.align ha) (registers c.a c.i)
      (by have := registers_project c.a c.i; rw [hy] at this; exact this) (by nofun)
    refine ⟨t,k.append g,(congrArg Storage.plain z).trans st,?_,fun var => (reg 0 (by decide)).trans (al var)⟩
    intro j hj
    apply Eq.trans (vals j hj)
    have vec : t.vec = u.vec := congrArg Storage.vec z
    simp only [RegCell.value,vec]
    cases h : j.vec
    · have valid := (ok.access j hj).1
      have mem : j.reg ∈ abiLive .amd64 := by
        simp [RegCell.valid,h,ISA.arm,gpX] at valid
        simp [abiLive]; omega
      rw [reg _ mem]
    · rfl
  | arm64 =>
    obtain ⟨u,k,st,_⟩ := skip_abi .arm64 env s ha (registers c.x c.i)
      (by have := registers_project c.x c.i; rw [hx] at this; exact this) ok.skip
    obtain ⟨t,g,z,vals,al⟩ := registers_run .arm64 env u (k.align ha) _ _ hy ok.order
      (by rw [k.fp,st]; exact ok.access) ok.count ok.reserve
    rw [k.fp,show u.mem = s.mem from congrArg Storage.mem st] at vals
    exact ⟨t,k.append g,z.trans (congrArg Storage.plain st),vals,al⟩

def outgoingImage (a : ISA) (fp : W) (st : Storage) (depth : Nat) (c : Call) :=
  (outgoingMoves depth (c.active a) c.i).foldl (Move.eval fp) st

structure MarshalOK (a : ISA) (fp : W) (st : Storage) (depth : Nat) (c : Call) : Prop where
  x : c.x.cur.arm = false
  arm : c.a.cur.arm = true
  skip : a = .arm64 → SafeX ((outgoingMoves depth c.x c.i).flatMap Move.code)
  moves : Move.SafeList fp st (outgoingMoves depth (c.active a) c.i)
  regs : RegisterOK a fp (outgoingImage a fp st depth c) c

theorem marshal_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (depth : Nat) (c : Call)
    (ok : MarshalOK a (s.reg a.fp) s.storage depth c) :
    let st := outgoingImage a (s.reg a.fp) s.storage depth c
    ∃ t, Chain a env s (callArgs depth c) t ∧ t.storage.plain = st.plain ∧
      LoadedRegs a (s.reg a.fp) st.mem c t := by
  obtain ⟨u,k,m⟩ := move_pair a env s ha _ _ ok.x ok.arm (fun p => outgoingMoves depth p c.i)
    ok.skip ok.moves
  obtain ⟨t,g,z,vals⟩ := register_pair a env u (k.align ha) c ok.x ok.arm (by rw [k.fp,m]; exact ok.regs)
  have mem : u.mem = (outgoingImage a (s.reg a.fp) s.storage depth c).mem := congrArg Storage.mem m
  rw [k.fp,mem] at vals
  rw [m] at z
  exact ⟨t,k.append g,z,vals⟩

def nativeLink (a : ISA) (st : Storage) (sp link : W) :=
  if a.arm then st else st.poke (sp-8) link

structure AtCallee (a : ISA) (s t : State) (target link : W) : Prop where
  pc : t.pc = target.toNat
  fp : t.reg a.fp = s.reg a.fp
  sp : t.reg a.sp = if a.arm then s.reg a.sp else s.reg a.sp-8
  lr : a = .arm64 → t.reg 30 = link
  mem : t.storage = nativeLink a s.storage (s.reg a.sp) link
  regs : ∀ j, (if a.arm then j ≤ 8 else gpX j) → t.reg j = s.reg j

theorem invoke_run (a : ISA) (env : Kernel) {s : State} {rom : ROM} (ha : s.pc%4 = 0)
    (target : W) (ld : QuietRead s (targetCell a s) target)
    (wr : a = .amd64 → QuietWrite s (s.reg a.sp-8))
    (code : At rom s.pc (raw invoke)) :
    ∃ n t, 0 < n ∧ Run (a.machine env rom) n s t ∧ AtCallee a s t target (word (s.pc+68)) := by
  cases a with
  | amd64 =>
    obtain ⟨t,r,pc,sp,st,regs⟩ := invoke_X env ld (wr rfl) code
    refine ⟨_,t,by decide,r,pc,regs 5 (by decide) (by decide),sp,by nofun,st,?_⟩
    intro j hj
    simp [ISA.arm,gpX] at hj
    exact regs j (by omega) (by omega)
  | arm64 =>
    obtain ⟨t,r,pc,lr,st,regs⟩ := invoke_A env ha ld code
    have keep (j) (hj : j ≤ 8 ∨ j = 29 ∨ j = 31) := regs j (by omega) (by omega) (by omega) (by omega)
    exact ⟨_,t,by decide,r,pc,keep 29 (by decide),keep 31 (by decide),fun _ => lr,st,
      fun j hj => keep j (.inl hj)⟩

end Dual

namespace Dual

def staged (a : ISA) (s : State) (target : W) :=
  s.storage.poke (targetCell a s) target

def callImage (a : ISA) (s : State) (depth : Nat) (c : Call) (target : W) :=
  outgoingImage a (s.reg a.fp) (staged a s target) depth c

structure CallOK (a : ISA) (s : State) (depth : Nat) (c : Call) (target : W) : Prop where
  space : CallSpace a s
  marshal : MarshalOK a (s.reg a.fp) (staged a s target) depth c
  protect : ∀ j, (targetCell a s).toNat ≤ j → j < (targetCell a s).toNat+8 →
    Move.traceByte (s.reg a.fp) (staged a s target) (outgoingMoves depth (c.active a) c.i) j = .addr j

theorem outgoing_nonmem (a : ISA) (fp : W) (st : Storage) (depth : Nat) (c : Call) :
    outgoingImage a fp st depth c = {st with mem := (outgoingImage a fp st depth c).mem} := by
  unfold outgoingImage
  generalize outgoingMoves depth (c.active a) c.i = ops
  induction ops generalizing st with
  | nil => rfl
  | cons op ops ih =>
    rw [List.foldl_cons]
    exact ih _

structure Passed (a : ISA) (s t : State) (depth : Nat) (c : Call) (target link : W) : Prop where
  pc : t.pc = target.toNat
  fp : t.reg a.fp = s.reg a.fp
  sp : t.reg a.sp = if a.arm then s.reg a.sp else s.reg a.sp-8
  lr : a = .arm64 → t.reg 30 = link
  mem : t.storage.plain = (nativeLink a (callImage a s depth c target) (s.reg a.sp) link).plain
  args : LoadedRegs a (s.reg a.fp) (callImage a s depth c target).mem c t

theorem call_run (a : ISA) (env : Kernel) {s : State} {rom : ROM} (ha : s.pc%4 = 0)
    (depth : Nat) (c : Call) (target : W) (ok : CallOK a s depth c target) (pre : Code)
    (setup : ∃ t, Chain a env s pre t ∧ t.reg a.tmp = target ∧ t.storage = s.storage)
    (code : At rom s.pc (raw (((pre ++ stageCall) ++ callArgs depth c) ++ invoke))) :
    let link := word (s.pc + (raw ((pre ++ stageCall) ++ callArgs depth c)).length + 68)
    ∃ n t, 0 < n ∧ Run (a.machine env rom) n s t ∧ Passed a s t depth c target link := by
  obtain ⟨u,k,val,mem⟩ := setup
  have wr : QuietWrite u (targetCell a u) := by
    rw [k.cell_eq]
    exact ok.space.write.transfer (congrArg Storage.wr mem) (congrArg Storage.obs mem)
  obtain ⟨v,g,st⟩ := stage_target a env u (k.align ha) wr
  rw [k.cell_eq,val,mem] at st
  have z := k.append g
  obtain ⟨w,j,m,args⟩ := marshal_run a env v (z.align ha) depth c (by rw [z.fp,st]; exact ok.marshal)
  rw [z.fp,st] at m args
  let image := callImage a s depth c target
  have plain : w.storage.plain = image.plain := m
  have same : w.storage.plain = {s.storage.plain with mem := image.mem} :=
    plain.trans (congrArg Storage.plain (outgoing_nonmem a (s.reg a.fp) (staged a s target) depth c))
  have memEq : w.mem = image.mem := congrArg Storage.mem plain
  have first := z.append j
  obtain ⟨n,run,tail⟩ := first.split code
  have read : QuietRead w (targetCell a w) target := by
    rw [first.cell_eq]
    refine ⟨⟨ok.space.write.1.1,?_,fun _ => ?_⟩,?_⟩
    · rw [show w.storage.rd = s.storage.rd from by have := congrArg Storage.rd same; exact this]
      exact ok.space.read
    · change readLE w.mem _ _ = _
      rw [memEq,← readLE_writeLE s.mem (targetCell a s).toNat 8 target.toNat target.isLt]
      apply readLE_ext
      intro p lo hi
      exact (Move.trace_exact (s.reg a.fp) (staged a s target)
        (outgoingMoves depth (c.active a) c.i) p).trans (by rw [ok.protect p lo hi]; rfl)
    · rw [show w.observable = s.observable from congrArg Storage.obs same]
      exact ok.space.write.2
  have push : a = .amd64 → QuietWrite w (w.reg a.sp-8) := by
    intro arch
    rw [first.sp,arch]
    exact (ok.space.ret arch).transfer (congrArg Storage.wr same) (congrArg Storage.obs same)
  obtain ⟨count,t,pos,last,entered⟩ := invoke_run a env (first.align ha) target read push tail
  rw [← first.pc]
  refine ⟨_,t,by omega,steps_append run last,entered.pc,entered.fp.trans first.fp,
    by rw [entered.sp,first.sp],entered.lr,?_,?_,?_⟩
  · rw [entered.mem,first.sp]
    cases a
    · exact congrArg (fun x : Storage => x.poke (s.reg ISA.amd64.sp-8) (word (w.pc+68))) plain
    · exact plain
  · intro j hj
    have valid := (ok.marshal.regs.access _ hj).1
    apply Eq.trans (args.1 j hj)
    have vec : t.vec = w.vec := by
      have h := congrArg Storage.vec entered.mem
      cases a <;> exact h
    simp only [RegCell.value,vec]
    cases h : j.vec
    · rw [entered.regs _ (by simpa only [RegCell.valid,h,Bool.false_eq_true,if_false] using valid)]
    · rfl
  · intro var
    have r := entered.regs 0 (by cases a <;> simp [ISA.arm,gpX])
    exact r.trans (args.2 var)

end Dual
