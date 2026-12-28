-- SPDX-License-Identifier: Apache-2.0
import Expansion

namespace Dual

theorem env_bit (x : W) (src dst i : Nat) (h : i < 64) :
    (envBit x src dst).getLsbD i = (decide (dst = i) && x.getLsbD src) := by
  simp only [envBit,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_one,decide_eq_true h,Bool.true_and]
  rcases Nat.lt_trichotomy dst i with lt|rfl|gt
  · simp [show i-dst ≠ 0 by omega,Nat.ne_of_lt lt]
  · simp
  · simp [gt,Nat.ne_of_gt gt]

theorem env_keep_bits (a flags : Bool) (i : Nat) (h : i < 64) :
    (envKeep a flags).getLsbD i = decide (i ∉ envMap a flags) := by
  have table : ∀ j : Fin 64, (envKeep a flags).getLsbD j.val = decide (j.val ∉ envMap a flags) := by
    cases a <;> cases flags <;> decide +kernel
  exact table ⟨i,h⟩

theorem env_untouched (a flags : Bool) (old x : W) (i : Nat) (outside : i ∉ envMap a flags) :
    (envWrite a flags old x).getLsbD i = old.getLsbD i := by
  by_cases h : i < 64
  · have off : ∀ p ∈ envOrder a flags true, p.1 ≠ i := by
      intro p hp eq
      have mem : p ∈ (envMap a flags).zipIdx := by
        unfold envOrder at hp; split at hp <;> simpa using hp
      exact outside (by
        have := List.mem_map_of_mem (f := Prod.fst) mem
        rw [List.zipIdx_map_fst,eq] at this; exact this)
    have fold : ∀ (ps : List (Nat × Nat)) (y : W), (∀ p ∈ ps, p.1 ≠ i) →
        (ps.foldl (fun z p => z ||| envBit x p.2 p.1) y).getLsbD i = y.getLsbD i := by
      intro ps
      induction ps with
      | nil => intro y _; rfl
      | cons p ps ih =>
        intro y neq
        rw [List.foldl_cons,ih _ (fun r hr => neq r (by simp [hr])),BitVec.getLsbD_or,env_bit _ _ _ _ h]
        simp [neq p (by simp)]
    rw [envWrite,fold _ _ off,BitVec.getLsbD_and,env_keep_bits _ _ _ h]
    simp [outside]
  · rw [BitVec.getLsbD_ge _ _ (by omega),BitVec.getLsbD_ge old _ (by omega)]

theorem env_read_bit (a flags : Bool) (x : W) (j b : Nat) (entry : (envMap a flags)[j]? = some b) :
    (envRead a flags x).getLsbD j = x.getLsbD b := by
  have len := List.getElem?_eq_some_iff.mp entry
  have lim : (envMap a flags).length ≤ 5 := by cases a <;> cases flags <;> decide
  have lt := len.choose
  have small : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases small with rfl|rfl|rfl|rfl|rfl <;> cases a <;> cases flags <;>
    simp [envMap] at entry <;> subst b <;>
    simp only [envRead,envOrder,envMap,List.zipIdx,Bool.false_and,Bool.and_false,Bool.false_eq_true,if_false,if_true,List.foldl_cons,List.foldl_nil,BitVec.getLsbD_or] <;>
    simp (disch := decide) only [env_bit] <;> simp

theorem env_write_bit (a flags : Bool) (old x : W) (j b : Nat)
    (entry : (envMap a flags)[j]? = some b) :
    (envWrite a flags old x).getLsbD b = x.getLsbD j := by
  have lt := (List.getElem?_eq_some_iff.mp entry).choose
  have lim : (envMap a flags).length ≤ 5 := by cases a <;> cases flags <;> decide
  have small : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases small with rfl|rfl|rfl|rfl|rfl <;> cases a <;> cases flags <;>
    simp [envMap] at entry <;> subst b <;>
    simp only [envWrite,envOrder,envMap,List.zipIdx,Bool.false_and,Bool.and_false,Bool.true_and,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,BitVec.getLsbD_or,BitVec.getLsbD_and] <;>
    simp (disch := decide) only [env_bit,env_keep_bits] <;> simp [envMap]

end Dual

namespace Dual

theorem env_read_high (a flags : Bool) (x : W) (j : Nat) (h : (envMap a flags).length ≤ j)
    (lim : j < 64) : (envRead a flags x).getLsbD j = false := by
  have fold : ∀ (ps : List (Nat × Nat)) (y : W), (∀ p ∈ ps, p.2 < j) →
      (ps.foldl (fun z p => z ||| envBit x p.1 p.2) y).getLsbD j = y.getLsbD j := by
    intro ps
    induction ps with
    | nil => intro y _; rfl
    | cons p ps ih =>
      intro y lt
      rw [List.foldl_cons,ih _ (fun r hr => lt r (by simp [hr])),BitVec.getLsbD_or,env_bit _ _ _ _ lim]
      simp [Nat.ne_of_lt (lt p (by simp))]
  rw [envRead,fold]
  · simp
  · intro p hp
    simp only [envOrder,Bool.and_false,Bool.false_and,Bool.false_eq_true,if_false] at hp
    obtain ⟨b,i⟩ := p
    have := (List.mem_zipIdx hp).2.1
    exact Nat.lt_of_lt_of_le (by simpa using this) h

theorem env_roundtrip (a flags : Bool) (old x : W) :
    envRead a flags (envWrite a flags old x) = zext (envMap a flags).length x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [zext,BitVec.getLsbD_setWidth,BitVec.getLsbD_setWidth,decide_eq_true hj,Bool.true_and]
  by_cases p : j < (envMap a flags).length
  · have entry := List.getElem?_eq_getElem p
    rw [env_read_bit _ _ _ _ _ entry,env_write_bit _ _ _ _ _ _ entry,decide_eq_true p,Bool.true_and]
  · rw [env_read_high _ _ _ j (by omega) hj,decide_eq_false p,Bool.false_and]

def cursorMask (take : Bool) : W := -(if take then 1 else 0)
def maskedChoice (mask reg stack : W) := (reg &&& mask) ||| ((mask ^^^ (-1)) &&& stack)

theorem select_address (take : Bool) (reg stack : W) :
    maskedChoice (cursorMask take) reg stack = if take then reg else stack := by
  cases take
  · change (reg &&& 0) ||| (BitVec.allOnes 64 &&& stack) = stack
    rw [BitVec.allOnes_and]; simp
  · change (reg &&& BitVec.allOnes 64) ||| (0 &&& stack) = reg
    rw [BitVec.and_allOnes]; simp

def cursorFits (offset : W) (step : Nat) : W :=
  if step == 0 then 1 else (IR.compare "sle" 64 offset (-word step)).getD 0

theorem cursor_fits (offset : W) (step : Nat) :
    cursorFits offset step = if step == 0 || decide (offset.toInt ≤ (-word step).toInt) then 1 else 0 := by
  by_cases e : step = 0
  · simp [e,cursorFits]
  · simp [cursorFits,e,IR.compare,sext]

theorem cursor_selection (stackOnly : Bool) (gp fp : W) (dg df : Nat) (reg stack : W) :
    let take := !stackOnly && (dg == 0 || decide (gp.toInt ≤ (-word dg).toInt)) &&
      (df == 0 || decide (fp.toInt ≤ (-word df).toInt))
    let mask := -(((if stackOnly then 0 else 1) &&& cursorFits gp dg) &&& cursorFits fp df)
    maskedChoice mask reg stack = if take then reg else stack := by
  dsimp only
  rw [cursor_fits,cursor_fits,← select_address _ reg stack]
  cases stackOnly <;> cases (dg == 0 || decide (gp.toInt ≤ (-word dg).toInt)) <;>
    cases (df == 0 || decide (fp.toInt ≤ (-word df).toInt)) <;> rfl

theorem cursor_update (arm take : Bool) (oldStack aligned offset : W) (step size : Nat) :
    let mask := cursorMask take
    maskedChoice mask oldStack (aligned+word (roundUp size 8)) =
      (if take then oldStack else aligned+word (roundUp size 8)) ∧
    maskedChoice mask (offset+word step) (if arm then 0 else offset) =
      (if take then offset+word step else if arm then 0 else offset) :=
  ⟨select_address _ _ _,select_address _ _ _⟩

theorem restore_value (x : W) :
    IR.intOp "or" 64 x ((IR.compare "eq" 64 x 0).getD 0) = some (if x == 0 then 1 else x) := by
  change some (x ||| (if x == 0 then (1 : W) else 0)) = _
  cases e : (x == 0) with
  | true => rw [beq_iff_eq.mp e]; rfl
  | false => simp

end Dual
