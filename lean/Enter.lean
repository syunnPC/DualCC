-- SPDX-License-Identifier: Apache-2.0
import ResultTransfer
import Prolog

namespace Dual

def activePlan (a : ISA) (x y : Plan) := if a.arm then y else x

theorem active_profile {x y : Plan} (hx : x.cur.arm = false) (hy : y.cur.arm = true) (a : ISA) :
    (activePlan a x y).cur.arm = a.arm := by cases a <;> assumption

theorem move_pair (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (x y : Plan) (hx : x.cur.arm = false) (hy : y.cur.arm = true)
    (moves : Plan → List Move) (safeX : a = .arm64 → SafeX ((moves x).flatMap Move.code))
    (safe : Move.SafeList (s.reg a.fp) s.storage (moves (activePlan a x y))) :
    ∃ t, Chain a env s (project x.cur.arm ((moves x).flatMap Move.code) ++
      project y.cur.arm ((moves y).flatMap Move.code)) t ∧
      t.storage = (moves (activePlan a x y)).foldl (Move.eval (s.reg a.fp)) s.storage := by
  rw [hx,hy]
  cases a with
  | amd64 =>
    obtain ⟨u,k,m,_⟩ := moves_run .amd64 env s ha _ safe
    obtain ⟨t,g,z,_,_⟩ := project_other .amd64 env u (k.align ha) ((moves y).flatMap Move.code) (by nofun)
    exact ⟨t,k.append g,z.trans m⟩
  | arm64 =>
    obtain ⟨u,k,m,_,_⟩ := project_other .arm64 env s ha _ safeX
    obtain ⟨t,g,z,_⟩ := moves_run .arm64 env u (k.align ha) (moves y)
      (by rw [k.fp,m]; exact safe)
    rw [k.fp,m] at z
    exact ⟨t,k.append g,z⟩

def abiLive : ISA → List Nat
  | .amd64 => [0,1,2,4,5,6,7,8,9,11]
  | .arm64 => [0,1,2,3,4,5,6,7,29,31]

theorem skip_abi (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (ps : Code)
    (family : project (!a.arm) ps = ps)
    (safe : a = .arm64 → ∀ p ∈ ps, accepts (abiLive .arm64) p = true) :
    ∃ t, Chain a env s ps t ∧ t.storage = s.storage ∧ ∀ j ∈ abiLive a, t.reg j = s.reg j := by
  have fam := List.filter_eq_self.mp family
  cases a with
  | amd64 =>
    obtain ⟨t,k,reg,st⟩ := skip_arm_X env s ps (fun p hp => beq_iff_eq.mp (fam p hp))
    exact ⟨t,⟨⟨_,k⟩,reg 5 (by decide),reg 4 (by decide)⟩,st,
      fun j hj => reg j (by simp [abiLive] at hj; omega)⟩
  | arm64 =>
    obtain ⟨n,t,k,_,st,reg⟩ := skip_live_A env s ha ps (abiLive .arm64)
      (fun p hp => ⟨beq_iff_eq.mp (fam p hp),safe rfl p hp⟩)
    exact ⟨t,⟨⟨n,k⟩,reg 29 (by decide),reg 31 (by decide)⟩,st,reg⟩

def bankImage (a : ISA) (s : State) := s.put (keptArg a) (savedArg a s)

def openedImage (a : ISA) (s : State) (depth : Nat) :=
  probeMem (headerMem a s) (newFrame a s) (probeValue a s) depth ((depth+4095)/4096)

theorem probe_nonmem (st : Storage) (p x : W) (depth n : Nat) :
    probeMem st p x depth n = {st with mem := (probeMem st p x depth n).mem} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [probeMem,List.range_succ,List.foldl_append]
    change (probeMem st p x depth n).poke _ _ = _
    conv => lhs; rw [ih]
    rfl

theorem opened_nonmem (a : ISA) (s : State) (depth : Nat) :
    openedImage a s depth = {s.storage with mem := (openedImage a s depth).mem} := by
  unfold openedImage
  apply Eq.trans (probe_nonmem _ _ _ _ _)
  cases a <;> rfl

def bankStorage (a : ISA) (s : State) (fr : Frame) : Storage :=
  let openFrame := openedImage a s fr.depth
  let cells := spillCells (activePlan a fr.x fr.a).cur
  {openFrame with mem := cells.foldl (RegCell.store (newFrame a s) (bankImage a s)) openFrame.mem}

def enteredStorage (a : ISA) (s : State) (m : Module) (fr : Frame) :=
  (incomingMoves m fr (activePlan a fr.x fr.a)).foldl (Move.eval (newFrame a s)) (bankStorage a s fr)

structure EnterOK (a : ISA) (s : State) (m : Module) (fr : Frame) : Prop where
  x : fr.x.cur.arm = false
  arm : fr.a.cur.arm = true
  bp : QuietWrite s (newFrame a s)
  lr : a = .arm64 → QuietWrite s (s.reg 31-8)
  probes : ∀ j < (fr.depth+4095)/4096, QuietWrite s (probeAt (newFrame a s) fr.depth (j+1))
  bank : ∀ j ∈ spillCells (activePlan a fr.x fr.a).cur,
    RegCell.Access a (newFrame a s) s.storage true j
  envelope : a = .arm64 → ∀ p ∈ spill fr.x.cur, accepts (abiLive .arm64) p = true
  skip : a = .arm64 → SafeX ((incomingMoves m fr fr.x).flatMap Move.code)
  moves : Move.SafeList (newFrame a s) (bankStorage a s fr) (incomingMoves m fr (activePlan a fr.x fr.a))

theorem bank_source {c : Cursor} {a : ISA} (profile : c.arm = a.arm)
    {j : RegCell} (hj : j ∈ spillCells c) (gp : j.vec = false) :
    BankGP a j.reg ∨ j.reg = keptArg a := by
  obtain ⟨win,arm,v,gp',fp,stack⟩ := c
  change arm = a.arm at profile
  subst arm
  have all : ∀ j ∈ spillCells ⟨win,a.arm,false,0,0,0⟩, j.vec = false →
      BankGP a j.reg ∨ j.reg = keptArg a := by
    cases a <;> cases win <;> simp only [BankGP] <;> decide
  exact all j hj gp

theorem spill_pair (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (x y : Cursor) (hx : x.arm = false) (hy : y.arm = true)
    (access : ∀ j ∈ spillCells (if a.arm then y else x), RegCell.Access a (s.reg a.fp) s.storage true j)
    (safe : a = .arm64 → ∀ p ∈ spill x, accepts (abiLive .arm64) p = true) :
    ∃ t, Chain a env s (spill y ++ spill x) t ∧
      t.storage = {s.storage with
        mem := (spillCells (if a.arm then y else x)).foldl (RegCell.store (s.reg a.fp) s) s.mem} := by
  cases a with
  | arm64 =>
    obtain ⟨u,k,st⟩ := spill_run .arm64 env s ha y hy access
    obtain ⟨t,g,z,_⟩ := skip_abi .arm64 env u (k.align ha) (spill x)
      (by rw [spill,hx]; exact reg_project _ _ _) safe
    exact ⟨t,k.append g,z.trans st⟩
  | amd64 =>
    obtain ⟨u,k,st,reg⟩ := skip_abi .amd64 env s ha (spill y)
      (by rw [spill,hy]; exact reg_project _ _ _) (by nofun)
    obtain ⟨t,g,z⟩ := spill_run .amd64 env u (k.align ha) x hx (by rw [k.fp,st]; exact access)
    have same : (spillCells x).foldl (RegCell.store (s.reg ISA.amd64.fp) u) s.mem =
        (spillCells x).foldl (RegCell.store (s.reg ISA.amd64.fp) s) s.mem := by
      apply RegCell.fold_same
      intro j hj acc
      have vec : u.vec = s.vec := congrArg Storage.vec st
      simp only [RegCell.store,RegCell.value,vec]
      cases gp : j.vec
      · have mem : j.reg ∈ abiLive .amd64 := by
          have := bank_source (a := .amd64) hx hj gp
          simp [abiLive,BankGP,keptArg] at *
          omega
        rw [reg _ mem]
      · rfl
    refine ⟨t,k.append g,?_⟩
    rw [z,k.fp,st,show u.mem = s.mem from congrArg Storage.mem st,same]; rfl

end Dual

namespace Dual

theorem enter_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (m : Module) (fr : Frame) (ok : EnterOK a s m fr) :
    ∃ n t, n > 0 ∧ Straight (a.machine env) n s (raw (enterCode m fr)) t ∧
      t.reg a.fp = newFrame a s ∧ t.reg a.sp = newFrame a s - word fr.depth ∧
      t.storage = enteredStorage a s m fr := by
  obtain ⟨n,u,pos,pro,st,fp,sp,res,gp⟩ := prolog_run a env s ha fr.depth ok.bp ok.lr ok.probes
  have ua : u.pc%4 = 0 := by rw [pro.1,Nat.add_mod,ha,raw_aligned]
  have eq : u.storage = {s.storage with mem := (openedImage a s fr.depth).mem} :=
    st.trans (opened_nonmem _ _ _)
  have profile := active_profile ok.x ok.arm a
  let p := activePlan a fr.x fr.a
  have sel : (if a.arm then fr.a.cur else fr.x.cur) = p.cur := by cases a <;> rfl
  obtain ⟨v,k,bank⟩ := spill_pair a env u ua _ _ ok.x ok.arm (by
    rw [sel,fp]
    intro j hj
    apply (ok.bank j hj).transport <;> simp only [eq,reduceCtorEq,false_implies]) ok.envelope
  rw [sel,fp] at bank
  have same : (spillCells p.cur).foldl (RegCell.store (newFrame a s) u) u.mem =
      (spillCells p.cur).foldl (RegCell.store (newFrame a s) (bankImage a s)) u.mem := by
    apply RegCell.fold_same
    intro j hj acc
    have vec : u.vec = (bankImage a s).vec := congrArg Storage.vec eq
    simp only [RegCell.store,RegCell.value,vec]
    cases h : j.vec
    · have keep : u.reg j.reg = (bankImage a s).reg j.reg := by
        rcases bank_source profile hj h with reg|saved
        · have ne : j.reg ≠ keptArg a := by cases a <;> simp [BankGP,keptArg] at * <;> omega
          simp [bankImage,ne,gp _ reg]
        · rw [saved,res]; simp [bankImage]
      rw [keep]
    · rfl
  have storage : v.storage = bankStorage a s fr := by
    rw [bank,same,show u.mem = (openedImage a s fr.depth).mem from congrArg Storage.mem st,st]
    rfl
  have vf := k.fp.trans fp
  obtain ⟨t,g,out⟩ := move_pair a env v (k.align ua) _ _ ok.x ok.arm (incomingMoves m fr)
    ok.skip (by rw [vf,storage]; exact ok.moves)
  rw [vf,storage] at out
  obtain ⟨j,save⟩ := k.steps
  obtain ⟨l,move⟩ := g.steps
  refine ⟨n+j+l,t,by omega,?_,g.fp.trans vf,g.sp.trans (k.sp.trans sp),out⟩
  rw [enterCode,raw_append,raw_append]
  exact (pro.append save).append move

end Dual
