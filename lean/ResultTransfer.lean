-- SPDX-License-Identifier: Apache-2.0
import RegisterPlan

namespace Dual

theorem project_append (arm : Bool) (xs ys : Code) :
    project arm (xs++ys) = project arm xs ++ project arm ys := List.filter_append _ _

theorem return_lanes_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (m : Module) (p : Plan) (r : Nat) (arg : Arg) (res : p.result = some arg)
    (profile : p.cur.arm = a.arm) (direct : arg.indirect = false)
    (safe : Move.SafeList (s.reg a.fp) s.storage (resultMoves arg r true))
    (order : RegCell.Ordered a (resultRegs p.cur arg true))
    (access : ∀ c ∈ resultRegs p.cur arg true, RegCell.Access a (s.reg a.fp)
      ((resultMoves arg r true).foldl (Move.eval (s.reg a.fp)) s.storage) false c) :
    let out := (resultMoves arg r true).foldl (Move.eval (s.reg a.fp)) s.storage
    ∃ t, Chain a env s (resultTransfer m p r false true) t ∧ t.storage.plain = out.plain ∧
      ∀ c ∈ resultRegs p.cur arg true, c.read (s.reg a.fp) out.mem = some (c.value t) := by
  obtain ⟨u,k,st,_⟩ := moves_run a env s ha _ safe
  obtain ⟨t,g,z,val,_⟩ := RegCell.load_list a env u (k.align ha) _ order
    (by rw [k.fp,st]; exact access)
  rw [st] at z
  change ∀ c ∈ resultRegs p.cur arg true, c.read (u.reg a.fp) u.storage.mem = some (c.value t) at val
  rw [k.fp,st] at val
  refine ⟨t,?_,z,val⟩
  simp only [resultTransfer,res,profile,direct,Bool.false_eq_true,if_false,if_true,project_append,
    Bool.not_true,reg_project]
  exact k.append g

def savePrimary (a : ISA) (s : State) :=
  if a.arm then s else s.put 11 (s.reg 0)

theorem save_primary (a : ISA) (env : Kernel) (s : State) :
    ∃ t, Chain a env s (project a.arm (if a.arm then [] else [x86 0x4989c3])) t ∧
      t.storage = s.storage ∧ t.reg = (savePrimary a s).reg := by
  cases a with
  | arm64 => exact ⟨s,.nil _ _ _,rfl,rfl⟩
  | amd64 =>
    have h := move_X env s 0x49 0x89 0xc3 0 11 (by intro; rfl)
    exact ⟨_,⟨⟨2,h⟩,rfl,rfl⟩,rfl,rfl⟩

def captureImage (a : ISA) (s : State) (p : Plan) (arg : Arg) : Storage :=
  {s.storage with mem := (resultRegs p.cur arg false).foldl (RegCell.store (s.reg a.fp) (savePrimary a s)) s.mem}

theorem capture_lanes_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (m : Module) (p : Plan) (r : Nat) (arg : Arg) (res : p.result = some arg)
    (profile : p.cur.arm = a.arm) (direct : arg.indirect = false)
    (distinct : (resultRegs p.cur arg false).Pairwise RegCell.other)
    (access : ∀ c ∈ resultRegs p.cur arg false, RegCell.Access a (s.reg a.fp) s.storage true c)
    (safe : Move.SafeList (s.reg a.fp) (captureImage a s p arg) (resultMoves arg r false)) :
    ∃ t, Chain a env s (resultTransfer m p r false false) t ∧
      t.storage = (resultMoves arg r false).foldl (Move.eval (s.reg a.fp)) (captureImage a s p arg) := by
  obtain ⟨u,k,st,reg⟩ := save_primary a env s
  obtain ⟨v,g,z⟩ := RegCell.store_list a env u (k.align ha) _ distinct
    (by rw [k.fp,st]; exact access)
  have same : RegCell.store (u.reg a.fp) u = RegCell.store (s.reg a.fp) (savePrimary a s) := by
    have vec : u.vec = (savePrimary a s).vec := by
      have h : u.vec = s.vec := congrArg Storage.vec st
      cases a <;> exact h
    funext mem c
    rw [k.fp]; simp only [RegCell.store,RegCell.value,reg,vec]
  have prev : v.storage = captureImage a s p arg := by
    rw [z,same,st,show u.mem = s.mem from congrArg Storage.mem st]; rfl
  have head := k.append g
  obtain ⟨t,l,out,_⟩ := moves_run a env v (head.align ha) (resultMoves arg r false)
    (by rw [head.fp,prev]; exact safe)
  rw [head.fp,prev] at out
  refine ⟨t,?_,out⟩
  simp only [resultTransfer,res,profile,direct,Bool.false_eq_true,if_false,if_true,project_append,
    Bool.not_false,reg_project]
  exact head.append l

def hiddenCopy (m : Module) (p : Plan) (r : Nat) (arg : Arg) :=
  Move.copy (hiddenCell p.cur) true 0 (slot r) true 0 (m.region arg.ty).size

theorem hidden_return_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (m : Module) (p : Plan) (r : Nat) (arg : Arg) (res : p.result = some arg)
    (profile : p.cur.arm = a.arm) (indirect : arg.indirect = true)
    (safe : Move.Safe (s.reg a.fp) s.storage (hiddenCopy m p r arg)) :
    let fp := s.reg a.fp
    let dest := CursorAction.get fp s.mem (hiddenCell p.cur)
    let src := CursorAction.get fp s.mem (slot r)
    ∃ t, Chain a env s (resultTransfer m p r false true) t ∧
      t.storage = {s.storage with mem := blit s.mem dest.toNat src.toNat (m.region arg.ty).size} ∧
      (a = .amd64 → t.reg 0 = dest) ∧
      ∀ j < (m.region arg.ty).size, t.mem (dest.toNat+j) = s.mem (src.toNat+j) := by
  obtain ⟨u,k,st⟩ := Move.run a env s ha _ safe
  intro fp dest src
  have mem : u.storage = {s.storage with mem := blit s.mem dest.toNat src.toNat (m.region arg.ty).size} := by
    simp only [st,Move.eval,hiddenCopy,CursorAction.base,if_true,cell_zero]
    rfl
  have bytes (t : State) (eq : t.storage = u.storage) (j) (hj : j < (m.region arg.ty).size) :
      t.mem (dest.toNat+j) = s.mem (src.toNat+j) := by
    change t.storage.mem _ = _
    rw [eq,mem]; exact blit_inside _ _ _ hj
  simp only [resultTransfer,res,profile,indirect,Bool.false_eq_true,if_false,if_true,
    Bool.not_true,project_append]
  cases a with
  | arm64 =>
    simp only [ISA.arm,if_true,project,List.filter_nil,List.append_nil]
    exact ⟨u,k.toChain,mem,by nofun,bytes _ rfl⟩
  | amd64 =>
    obtain ⟨hd,_,_,_,_,_,keep,_⟩ := safe
    obtain ⟨rd,defn⟩ := hd rfl
    have read : QuietRead u (cell (u.reg ISA.amd64.fp) (hiddenCell p.cur)) dest := by
      rw [k.fp]
      change u.storage.valid _ _ _ _ ∧ u.storage.obs _ = false
      rw [mem]
      refine ⟨⟨rd.size,rd.perm,fun _ => Eq.trans ?_ (CursorAction.read_word defn)⟩,rd.silent 0 (by decide)⟩
      apply readLE_ext
      intro j lo hi
      have dis := keep rfl
      simp only [CursorAction.base,if_true,cell_zero,DisjointBytes] at dis
      apply blit_outside
      unfold dest fp
      change j < _ ∨ _ ≤ j
      change _ ≤ _ ∨ _ ≤ _ at dis
      simp only [State.storage] at dis
      omega
    obtain ⟨t,g,val,_,out⟩ := Projected.read .amd64 true env u (k.align ha) _ _ read
    exact ⟨t,k.toChain.append g.toChain,out.trans mem,fun _ => val,bytes _ out⟩

end Dual
