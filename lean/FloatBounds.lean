-- SPDX-License-Identifier: Apache-2.0
import FloatPack

namespace Dual.Runtime
open IEEE

set_option exponentiation.threshold 4096

def mantissa (t : Format) (x : Nat) := x%t.unit + if x ≥ t.unit then t.unit else 0
def exponent (t : Format) (x : Nat) : Int :=
  let e := x/t.unit
  ((if e = 0 then 1 else e : Nat) : Int) - t.bias - t.f
def signaling (t : Format) (x : Nat) :=
  decide (x > t.inf ∧ (x/(t.unit/2))%2 = 0)

theorem mantissa_eq (t : Format) (x : Nat) : mantissa t x = coeff t x := by
  have := (format_bounds t).1
  simp only [mantissa,coeff,Nat.div_eq_zero_iff_lt this]
  split <;> split <;> omega

theorem exponent_eq (t : Format) (x : Nat) : exponent t x = power t x := by
  simp only [exponent,power]; generalize x/t.unit = a; split <;> omega

theorem signaling_eq (t : Format) {x : Nat} (h : x < t.sign) :
    signaling t x = signal t x := by
  apply Bool.eq_iff_iff.mpr
  cases t <;> simp only [decide_eq_true_eq,signaling,signal,Format.nan,Format.inf,Format.sign,Format.emax,
    Format.bias,Format.unit,Format.f] at * <;> omega

theorem mag_fit (t : Format) (x : Nat) : mag t x < t.sign :=
  Nat.mod_lt _ (by cases t <;> decide)

theorem coeff_bound (t : Format) (x : Nat) : coeff t x < 2^53 := by
  have k := format_bounds t
  have := Nat.mod_lt x k.1
  unfold coeff; split <;> omega

theorem coeff_zero (t : Format) (x : Nat) : coeff t x = 0 ↔ x = 0 := by
  cases t <;> simp only [coeff,Format.unit,Format.f] <;> split <;> omega

theorem exponent_range (t : Format) {x y : Nat} (fx : x < t.inf) (fy : y < t.inf) :
    -2045 ≤ power t x - power t y ∧ power t x - power t y ≤ 2045 := by
  have hx := (finite_fields t fx).1
  have hy := (finite_fields t fy).1
  unfold Representable Format.emin Format.low at hx hy
  have := format_bounds t
  omega

theorem ordered_fields (t : Format) {x y : Nat} (lt : y < x) :
    power t y ≤ power t x ∧
    (power t y = power t x → coeff t y < coeff t x) ∧
    (power t y < power t x → t.unit ≤ coeff t x) ∧ coeff t y < 2*t.unit := by
  cases t <;> simp only [coeff,power,Format.unit,Format.f] <;> split <;> split <;> omega

theorem align_strict (t : Format) {x y : Nat} (lt : y < x) :
    coeff t y < liftTo t x (power t y) := by
  obtain ⟨le,small,large,upper⟩ := ordered_fields t lt
  unfold liftTo
  by_cases eq : power t y = power t x
  · rw [eq,Int.sub_self,Int.toNat_zero,Nat.pow_zero,Nat.mul_one]
    exact small eq
  · have := large (by omega)
    have := Nat.mul_le_mul_left (coeff t x) (Nat.pow_le_pow_right (n := 2) (by decide)
      (show 1 ≤ (power t x-power t y).toNat by omega))
    omega

theorem align_order (t : Format) {x y : Nat} (le : y ≤ x) :
    power t y ≤ power t x ∧ coeff t y ≤ liftTo t x (power t y) := by
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · simp [liftTo]
  · exact ⟨(ordered_fields t lt).1,Nat.le_of_lt (align_strict t lt)⟩

theorem rank_strict (t : Format) {x y : Nat} (lt : y < x) :
    rank t y < rank t x := by
  have h := Nat.mul_lt_mul_of_pos_right (align_strict t lt)
    (Nat.two_pow_pos (power t y-t.emin).toNat)
  have le := (ordered_fields t lt).1
  have low : t.emin ≤ power t y := by unfold power Format.emin Format.low; omega
  rw [liftTo,Nat.mul_assoc,← Nat.pow_add,
    show (power t x-power t y).toNat + (power t y-t.emin).toNat = (power t x-t.emin).toNat by omega] at h
  exact h

theorem rank_zero (t : Format) (x : Nat) : rank t x = 0 ↔ x = 0 := by
  simp [rank,liftTo,Nat.mul_eq_zero,coeff_zero,Nat.ne_of_gt (Nat.two_pow_pos _)]

theorem rank_order (t : Format) (x y : Nat) :
    (rank t x < rank t y ↔ x < y) ∧ (rank t x = rank t y ↔ x = y) := by
  rcases Nat.lt_trichotomy x y with lt|eq|gt
  · have := rank_strict t lt; omega
  · simp [eq]
  · have := rank_strict t gt; omega

def initNat (n : Nat) := init (BitVec.ofNat 64 n)

theorem initNat_spec {n : Nat} (lt : n < 2^64) :
    (initNat n).val = n ∧ BigInv (initNat n) := by
  obtain ⟨v,_,h⟩ := init_spec (BitVec.ofNat 64 n)
  exact ⟨v.trans (by simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]),h⟩

theorem init_coeff (t : Format) (x : Nat) :
    (initNat (coeff t x)).val = coeff t x ∧ BigInv (initNat (coeff t x)) :=
  initNat_spec (by have := coeff_bound t x; omega)

theorem add_capacity (t : Format) {x y : Nat} (le : y ≤ x) (fx : x < t.inf) :
    liftTo t x (power t y) + coeff t y < B^66 := by
  have gap := exponent_range t fx (Nat.lt_of_le_of_lt le fx)
  have lt := Nat.mul_lt_mul_of_pos_right (coeff_bound t x)
    (Nat.two_pow_pos (power t x-power t y).toNat)
  rw [← Nat.pow_add] at lt
  have hi := Nat.pow_le_pow_right (n := 2) (by decide)
    (show 53+(power t x-power t y).toNat ≤ 2098 by omega)
  have := coeff_bound t y
  unfold liftTo B
  omega

theorem division_capacity (t : Format) {p q : Big} (hp : BigInv p) (hq : BigInv q)
    (pn : 0 < p.val) (qn : 0 < q.val) (pl : p.val < 2^53) (ql : q.val < 2^53)
    {e : Int} (emin : -2045 ≤ e) :
    let s := scale t p.val q.val e
    scaledNum p.val s < B^66 ∧ scaledDen q.val s * 2 < B^66 := by
  have b := binade_limits hp hq pn qn
  have l := (length_le hp).mpr pl
  have r := (length_le hq).mpr ql
  have f := format_bounds t
  unfold gap at b
  let s := scale t p.val q.val e
  have a : s.toNat ≤ 106 := by unfold s scale bin; omega
  have d : (-s).toNat ≤ 2045 := by unfold s scale bin; omega
  have n := Nat.mul_lt_mul_of_pos_right pl (Nat.two_pow_pos s.toNat)
  have m := Nat.mul_lt_mul_of_pos_right ql (Nat.two_pow_pos (-s).toNat)
  rw [← Nat.pow_add] at n m
  have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.add_le_add_left a 53)
  have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.add_le_add_left d 53)
  change p.val * 2^s.toNat < B^66 ∧ q.val * 2^(-s).toNat * 2 < B^66
  unfold B
  omega

end Dual.Runtime
