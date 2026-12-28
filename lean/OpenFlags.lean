-- SPDX-License-Identifier: Apache-2.0
import Cells

namespace Dual

theorem swap_bit (x : W) (i : Nat) (hi : i < 64) :
    (swapFlags x).getLsbD i =
      x.getLsbD (if i = 14 ∨ i = 15 then i+2 else if i = 16 ∨ i = 17 then i-2 else i) := by
  have masks : ∀ j : Fin 64,
      (0xfffffffffffc3fff : W).getLsbD j.val = decide (j.val < 14 ∨ 17 < j.val) ∧
      (0xc000 : W).getLsbD j.val = decide (14 ≤ j.val ∧ j.val ≤ 15) ∧
      (0x30000 : W).getLsbD j.val = decide (16 ≤ j.val ∧ j.val ≤ 17) := by decide
  simp only [swapFlags,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight,decide_eq_true hi,Bool.true_and]
  rw [Nat.add_comm 2 i,(masks ⟨i,hi⟩).1,(masks ⟨i-2,by omega⟩).2.1]
  by_cases h : i+2 < 64
  · rw [(masks ⟨i+2,h⟩).2.2]
    split
    · rename_i p
      simp [show ¬(i < 14 ∨ 17 < i) by omega,show ¬(14 ≤ i-2 ∧ i-2 ≤ 15) by omega,
        show 16 ≤ i+2 ∧ i+2 ≤ 17 by omega]
    · split
      · simp [show ¬(i < 14 ∨ 17 < i) by omega,show 14 ≤ i-2 ∧ i-2 ≤ 15 by omega,
          show ¬(16 ≤ i+2 ∧ i+2 ≤ 17) by omega,show ¬i < 2 by omega] <;> omega
      · simp [show i < 14 ∨ 17 < i by omega,show ¬(14 ≤ i-2 ∧ i-2 ≤ 15) by omega,
          show ¬(16 ≤ i+2 ∧ i+2 ≤ 17) by omega] <;> omega
  · rw [BitVec.getLsbD_ge (0x30000 : W) _ (by omega)]
    simp [show ¬(i = 14 ∨ i = 15) by omega,show ¬(i = 16 ∨ i = 17) by omega,
      show 17 < i by omega,show ¬(14 ≤ i-2 ∧ i-2 ≤ 15) by omega]

theorem swap_involution (x : W) : swapFlags (swapFlags x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [swap_bit _ _ hj,swap_bit _ _ (by split <;> first | omega | split <;> omega)]
  congr 1
  by_cases h : j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17
  · rcases h with rfl|rfl|rfl|rfl <;> rfl
  · simp [show ¬(j = 14 ∨ j = 15) by omega,show ¬(j = 16 ∨ j = 17) by omega]

def flagBody (src : Int) :=
  imm (-8) "and" src (-0x3c001) ++ imm (-16) "and" src 0xc000 ++
  imm (-16) "shl" (-16) 2 ++ imm (-24) "and" src 0x30000 ++
  imm (-24) "lshr" (-24) 2 ++ binary (-8) "or" (-8) (-16) ++ binary (-8) "or" (-8) (-24)

theorem flags_calc (r : Nat) (x : W) :
    ∃ v, Calc (oneWord (slot r) x) (flagBody (slot r)) v ∧ v (-8) = some (swapFlags x) := by
  have low : slot r ≤ -320 := by unfold slot; omega
  have n : slot r ≠ -104 := by omega
  have k := imm_run (.scalar .band) (d := -8) (by decide) (e := slot r)
    (v := oneWord (slot r) x) (x := x) (by simp [oneWord,setWord]) n (-0x3c001)
  have l := k.append (imm_run (.scalar .band) (d := -16) (by decide) (e := slot r)
    (x := x) (by simp [setWord,oneWord,n,show slot r ≠ -8 by omega]) n 0xc000)
  have m := l.append (imm_run (.scalar .shl) (d := -16) (by decide) (e := -16) rfl (by decide) 2)
  have g := m.append (imm_run (.scalar .band) (d := -24) (by decide) (e := slot r)
    (x := x) (by simp [setWord,oneWord,n,show slot r ≠ -8 by omega,show slot r ≠ -16 by omega]) n 0x30000)
  have h := g.append (imm_run (.scalar .lshr) (d := -24) (by decide) (e := -24) rfl (by decide) 2)
  have j := h.append (binary_run (.scalar .bor) (d := -8) (by decide) (e := -8) (f := -16) rfl rfl)
  have z := j.append (binary_run (.scalar .bor) (d := -8) (by decide) (e := -8) (f := -24) rfl rfl)
  exact ⟨_,z,rfl⟩

theorem openFlags_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    {l : StackMap} (fp : s.reg a.fp = word l.level.fp) (p : Perms l s.storage)
    (r : Nat) (hr : r < l.level.count) (x : W) (rd : QuietRead s (l.atCell (slot r)) x) :
    ∃ t, Chain a env s (openFlags (slot r)) t ∧ PrivateEdit l s.storage t.storage ∧
      (a = .arm64 → QuietRead t (l.atCell (-8)) (swapFlags x)) ∧
      (a = .amd64 → t.storage = s.storage ∧ t.flags = s.flags) := by
  cases a
  · obtain ⟨t,k,m,f,_⟩ := project_other .amd64 env s ha (flagBody (slot r)) (by nofun)
    exact ⟨t,k,by rw [m]; exact .refl _ _,by nofun,fun _ => ⟨m,f⟩⟩
  · obtain ⟨v,c,e⟩ := flags_calc r x
    obtain ⟨t,k,m,h⟩ := c .arm64 true env l s ha fp p (.single hr rd)
    exact ⟨t,k.toChain,m,fun _ => (h _ _ e).2,by nofun⟩

end Dual
