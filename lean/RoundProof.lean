-- SPDX-License-Identifier: Apache-2.0
import IEEE754

namespace Dual.IEEE

set_option exponentiation.threshold 4096

def OnGrid (t : Format) (k : Int) (m : Nat) :=
  t.low ≤ k ∧ (t.low < k → t.unit ≤ m) ∧ m ≤ 2*t.unit

theorem lower_grid (t : Format) {n d : Nat} (pn : 0 < n) (pd : 0 < d) (e : Int) :
    let s := scale t n d e
    let m := scaledNum n s / scaledDen d s
    OnGrid t (bin t n d e) m ∧ OnGrid t (bin t n d e) (m+1) := by
  obtain ⟨hi,lo⟩ := scaled_bounds t pn pd e
  let s := scale t n d e
  have pos : 0 < scaledDen d s := Nat.mul_pos pd (Nat.two_pow_pos _)
  have l : t.low < bin t n d e → t.unit ≤ scaledNum n s / scaledDen d s := by
    intro lt
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]; exact lo lt
  have u : scaledNum n s / scaledDen d s < 2*t.unit := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm]
    rw [Nat.pow_succ'] at hi
    exact hi
  have k : t.low ≤ bin t n d e := Int.le_max_left _ _
  exact ⟨⟨k,l,Nat.le_of_lt u⟩,⟨k,fun h => Nat.le_succ_of_le (l h),u⟩⟩

-- A smaller exponent cannot reach the lower neighbor. A larger one
-- is an integral multiple of this grid's spacing.
theorem adjacent {t : Format} {k : Int} {lo : Nat} (h : OnGrid t k lo)
    {m : Nat} {e : Int} (r : Representable t m e) :
    let delta := e - (k - t.f)
    let x := scaledNum m delta
    let b := scaledDen 1 delta
    x ≤ lo*b ∨ (lo+1)*b ≤ x := by
  simp only [scaledNum,scaledDen,Nat.one_mul]
  by_cases ge : k - t.f ≤ e
  · rw [show (-(e-(k-t.f))).toNat = 0 by omega,Nat.pow_zero,Nat.mul_one,Nat.mul_one]
    omega
  · rw [show (e-(k-t.f)).toNat = 0 by omega,Nat.pow_zero,Nat.mul_one]
    have min := r.2.1
    unfold Format.emin at min
    have ge := h.2.1 (by omega)
    have u := r.1
    have p := Nat.pow_le_pow_right (n := 2) (by decide)
      (show 1 ≤ (-(e-(k-t.f))).toNat by omega)
    have := Nat.mul_le_mul_left lo p
    omega

theorem grid_representable {t : Format} {k : Int} {m : Nat} (h : OnGrid t k m)
    (fit : ¬ ((t.bias : Int) < k ∨ k = t.bias ∧ 2*t.unit ≤ m)) :
    if m = 2*t.unit then Representable t t.unit (k+1-t.f)
    else Representable t m (k-t.f) := by
  have pos := (format_bounds t).1
  unfold OnGrid at h
  unfold Representable Format.emin
  split <;> omega

theorem selected_grid {t : Format} {k : Int} {a b : Nat}
    (mode : RoundMode) (s : Bool)
    (grid : OnGrid t k (a/b) ∧ OnGrid t k (a/b+1)) :
    OnGrid t k (nearest mode s a b) := by
  rw [nearest]
  cases upper mode s a b
  · exact grid.1
  · exact grid.2

theorem rounded_encoding {t : Format} {k : Int} {m : Nat} (s : Bool)
    (h : OnGrid t k m) (fit : ¬ ((t.bias : Int) < k ∨ k = t.bias ∧ 2*t.unit ≤ m)) :
    decode t (BitVec.ofNat 64 (encodeFinite t s m (k-t.f))) =
      if m = 0 then .zero s
      else if m = 2*t.unit then .finite s t.unit (k+1-t.f) else .finite s m (k-t.f) := by
  have rep := grid_representable h fit
  have pos := (format_bounds t).1
  split at rep
  · rename_i eq
    have ke := h.1
    have same : encodeFinite t s m (k-t.f) = encodeFinite t s t.unit (k+1-t.f) := by
      unfold encodeFinite Format.emin
      rw [show (k+1-t.f-(t.low-t.f)).toNat = (k-t.f-(t.low-t.f)).toNat+1 by omega,Nat.succ_mul]
      congr 1; omega
    rw [same,decode_encodeFinite _ rep,if_neg (by omega : t.unit ≠ 0),
      if_neg (by omega : m ≠ 0),if_pos eq]
  · rename_i ne
    rw [decode_encodeFinite _ rep,if_neg ne]

theorem inexact_iff (t : Format) (mode : RoundMode) (s : Bool) (k : Int) (a b : Nat) :
    let m := nearest mode s a b
    (roundGrid t mode s k a b).flags.testBit 4 = true ↔
    (t.bias : Int) < k ∨ (k = t.bias ∧ 2*t.unit ≤ m) ∨ m*b ≠ a := by
  simp only [roundGrid]
  split
  · exact iff_of_true (by change (20 : Nat).testBit 4 = true; decide) (by omega)
  split
  · exact iff_of_false (by change (0 : Nat).testBit 4 ≠ true; decide) (by omega)
  split
  · exact iff_of_true (by change (24 : Nat).testBit 4 = true; decide) (by omega)
  · exact iff_of_true (by change (16 : Nat).testBit 4 = true; decide) (by omega)

theorem tiny_iff (t : Format) (mode : RoundMode) (s : Bool) (k : Int) (a b : Nat)
    (grid : OnGrid t k (nearest mode s a b)) :
    let m := nearest mode s a b
    (roundGrid t mode s k a b).flags.testBit 3 = true ↔ m < t.unit ∧ m*b ≠ a := by
  have low : t.low ≤ (t.bias : Int) := by cases t <;> decide
  unfold OnGrid at grid
  simp only [roundGrid]
  split
  · exact iff_of_false (by change (20 : Nat).testBit 3 ≠ true; decide) (by omega)
  split
  · exact iff_of_false (by change (0 : Nat).testBit 3 ≠ true; decide) (by omega)
  split
  · exact iff_of_true (by change (24 : Nat).testBit 3 = true; decide) (by omega)
  · exact iff_of_false (by change (16 : Nat).testBit 3 ≠ true; decide) (by omega)

theorem overflow_iff (t : Format) (mode : RoundMode) (s : Bool) (k : Int) (a b : Nat) :
    (roundGrid t mode s k a b).flags.testBit 2 = true ↔
    (t.bias : Int) < k ∨ (k = t.bias ∧ 2*t.unit ≤ nearest mode s a b) := by
  simp only [roundGrid]
  split
  · exact iff_of_true (by change (20 : Nat).testBit 2 = true; decide) ‹_›
  rename_i no
  split
  · exact iff_of_false (by change (0 : Nat).testBit 2 ≠ true; decide) no
  split
  · exact iff_of_false (by change (24 : Nat).testBit 2 ≠ true; decide) no
  · exact iff_of_false (by change (16 : Nat).testBit 2 ≠ true; decide) no

-- A quarter of a last-place unit above the largest finite binary32
-- value still rounds to that value in round-to-nearest mode.
theorem above_max_finite :
    4*(2^24-1) < (67108861 : Nat) ∧
    ieeeRound .f32 .nearestEven false 67108861 4 104 = ⟨0x7f7fffff,INEXACT⟩ := by
  have small : ¬ ratioLT 67108861 4 23 := by
    simp [ratioLT,scaledNum,scaledDen]
  have large : ratioLT 67108861 4 24 := by
    simp [ratioLT,scaledNum,scaledDen]
  rw [binade_spec (by decide) (by decide)] at small large
  have k : binade 67108861 4 = 23 := by omega
  simp only [ieeeRound,scale,bin,k]
  decide

end Dual.IEEE
