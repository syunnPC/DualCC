-- SPDX-License-Identifier: Apache-2.0
import FloatBounds

namespace Dual.Runtime
open IEEE
set_option exponentiation.threshold 4096

def nanInputs (t : Format) (x y : Nat) : Result :=
  ⟨t.nan,if signaling t x || signaling t y then 1 else 0⟩

theorem nan_inputs (t : Format) {x y : Nat} (hx : x < t.sign) (hy : y < t.sign) :
    nanInputs t x y = propagate t x y := by
  rw [nanInputs,signaling_eq t hx,signaling_eq t hy]; rfl

def finiteSum (t : Format) (mode : RoundMode) (sx sy : Bool) (x y : Nat) : Result :=
  let a := initNat (mantissa t x)
  let b := initNat (mantissa t y)
  let u := shift a (exponent t x - exponent t y).toNat
  pack t mode sx (combine u b (sx != sy)) (init 1) (exponent t y)

def largerFirst (t : Format) (mode : RoundMode) (sx sy : Bool) (x y : Nat) : Result :=
  if x = t.inf then ⟨signed t sx t.inf,0⟩
  else if x = y ∧ sx ≠ sy then ⟨signed t (decide (mode = .down)) 0,0⟩
  else finiteSum t mode sx sy x y

def add (t : Format) (mode : RoundMode) (sx sy : Bool) (x y : Nat) : Result :=
  if x > t.inf ∨ y > t.inf then nanInputs t x y
  else if x = t.inf ∧ y = t.inf ∧ sx ≠ sy then ⟨t.nan,1⟩
  else if y > x then largerFirst t mode sy sx y x
  else largerFirst t mode sx sy x y

theorem sum_swap (t : Format) (mode : RoundMode) (sx sy : Bool) (x y : Nat) :
    sumExact t mode sy sx y x = sumExact t mode sx sy x y := by
  simp only [sumExact,Int.min_comm (power t y), Int.add_comm (asInt sy _)]
  cases sx <;> cases sy <;> rfl

theorem sum_cancel (t : Format) (mode : RoundMode) {sx sy : Bool} (ne : sx ≠ sy) (x : Nat) :
    sumExact t mode sx sy x x = ⟨signed t (decide (mode = .down)) 0,0⟩ := by
  cases sx <;> cases sy <;> simp_all [sumExact,asInt,ieeeRound,Int.add_left_neg,Int.add_right_neg]

theorem sum_sign (sx sy : Bool) (a b : Nat) (le : b ≤ a)
    (ne : sx ≠ sy → b < a) (mode : RoundMode) :
    let z := asInt sx a + asInt sy b
    (if z = 0 then (if sx = sy then sx else decide (mode = .down)) else decide (z < 0)) = sx ∧
    z.natAbs = (if sx != sy then a-b else a+b) := by
  cases sx <;> cases sy <;> simp [asInt] at * <;> (try split) <;> omega

theorem finite_sum (t : Format) (mode : RoundMode) (sx sy : Bool) {x y : Nat}
    (le : y ≤ x) (fx : x < t.inf) (nc : ¬(x = y ∧ sx ≠ sy)) :
    finiteSum t mode sx sy x y = sumExact t mode sx sy x y := by
  obtain ⟨ex,ge⟩ := align_order t le
  have strict : sx ≠ sy → coeff t y < liftTo t x (power t y) :=
    fun h => align_strict t (Nat.lt_of_le_of_ne le (fun eq => nc ⟨eq.symm,h⟩))
  obtain ⟨sign,abs⟩ := sum_sign sx sy _ _ ge strict mode
  have fit := Nat.lt_of_lt_of_le (add_capacity t le fx)
    (Nat.pow_le_pow_right (n := B) (by decide) (show 66 ≤ 68 by decide))
  obtain ⟨va,ha⟩ := init_coeff t x
  obtain ⟨vb,hb⟩ := init_coeff t y
  let u := shift (initNat (coeff t x)) (power t x - power t y).toNat
  have bound : (initNat (coeff t x)).val * 2^(power t x - power t y).toNat < B^68 := by
    rw [va]; unfold liftTo at fit; omega
  obtain ⟨vu,hu,_⟩ := shift_spec ha bound
  rw [va] at vu
  change u.val = liftTo t x (power t y) at vu
  have eq : (combine u (initNat (coeff t y)) (sx != sy)).val =
      (if sx != sy then liftTo t x (power t y)-coeff t y else liftTo t x (power t y)+coeff t y) ∧
      BigInv (combine u (initNat (coeff t y)) (sx != sy)) := by
    cases (sx != sy)
    · have r := combine_add_spec hu hb (by change u.val + _ < _; rw [vu,vb]; exact fit)
      exact ⟨r.1.trans (by change u.val + _ = _; rw [vu,vb]; rfl),r.2⟩
    · have r := combine_sub_spec hu hb (by change _ ≤ u.val; rw [vu,vb]; exact ge)
      exact ⟨r.1.trans (by change u.val - _ = _; rw [vu,vb]; rfl),r.2⟩
  have ey : liftTo t y (power t y) = coeff t y := by simp [liftTo]
  simp only [finiteSum,mantissa_eq,exponent_eq,sumExact,Int.min_eq_right ex,ey,sign,abs]
  rw [pack_one _ _ _ _ eq.2,eq.1]

theorem larger_spec (t : Format) (mode : RoundMode) (sx sy : Bool) {x y : Nat}
    (le : y ≤ x) (fx : x ≤ t.inf) :
    largerFirst t mode sx sy x y =
      if x = t.inf then ⟨signed t sx t.inf,0⟩ else sumExact t mode sx sy x y := by
  unfold largerFirst
  split
  · rfl
  split
  · rename_i h
    rw [h.1,sum_cancel t mode h.2]
  · exact finite_sum t mode sx sy le (by omega) ‹_›

theorem add_spec (t : Format) (mode : RoundMode) (sx sy : Bool) {x y : Nat}
    (hx : x < t.sign) (hy : y < t.sign) :
    add t mode sx sy x y = addSigns t mode sx sy x y := by
  unfold add addSigns
  split
  · exact nan_inputs t hx hy
  split
  · rfl
  split
  · rw [larger_spec t mode sy sx (by omega : x ≤ y) (by omega),sum_swap,if_neg (by omega : x ≠ t.inf)]
  · rw [larger_spec t mode sx sy (by omega : y ≤ x) (by omega)]
    split
    · rfl
    · rw [if_neg (by omega : y ≠ t.inf)]

def mul (t : Format) (mode : RoundMode) (u v : Nat) : Result :=
  let x := mag t u
  let y := mag t v
  let s := signBit t u != signBit t v
  if x > t.inf ∨ y > t.inf then nanInputs t x y
  else if (x = t.inf ∧ y = 0) ∨ (y = t.inf ∧ x = 0) then ⟨t.nan,1⟩
  else if x = t.inf ∨ y = t.inf then ⟨signed t s t.inf,0⟩
  else pack t mode s (product (BitVec.ofNat 64 (mantissa t x)) (BitVec.ofNat 64 (mantissa t y)))
    (init 1) (exponent t x + exponent t y)

theorem coeff_word (t : Format) (x : Nat) :
    (BitVec.ofNat 64 (coeff t x)).toNat = coeff t x := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := coeff_bound t x; omega)]

theorem mul_spec (t : Format) (mode : RoundMode) (u v : Nat) :
    mul t mode u v = ieeeMul t mode u v := by
  have inf : t.inf ≠ 0 := by cases t <;> decide
  simp only [mul,ieeeMul,mantissa_eq,exponent_eq,nan_inputs t (mag_fit t u) (mag_fit t v),
    pack_one _ _ _ _ (product_spec _ _).2.2,(product_spec _ _).1,coeff_word]
  repeat' first | rfl | split | omega

def div (t : Format) (mode : RoundMode) (u v : Nat) : Result :=
  let x := mag t u
  let y := mag t v
  let s := signBit t u != signBit t v
  if x > t.inf ∨ y > t.inf then nanInputs t x y
  else if (x = t.inf ∧ y = t.inf) ∨ (x = 0 ∧ y = 0) then ⟨t.nan,1⟩
  else if x = t.inf then ⟨signed t s t.inf,0⟩
  else if y = 0 then ⟨signed t s t.inf,2⟩
  else if y = t.inf ∨ x = 0 then ⟨signed t s 0,0⟩
  else pack t mode s (initNat (mantissa t x)) (initNat (mantissa t y))
    (exponent t x - exponent t y)

theorem finite_div (t : Format) (mode : RoundMode) (s : Bool) {x y : Nat}
    (fx : x < t.inf) (fy : y < t.inf) (nz : y ≠ 0) :
    pack t mode s (initNat (coeff t x)) (initNat (coeff t y)) (power t x - power t y) =
      ieeeRound t mode s (coeff t x) (coeff t y) (power t x - power t y) := by
  obtain ⟨vx,hx⟩ := init_coeff t x
  obtain ⟨vy,hy⟩ := init_coeff t y
  have pos : 0 < (initNat (coeff t y)).val := by
    rw [vy]; exact Nat.pos_of_ne_zero (mt (coeff_zero t y).mp nz)
  rw [pack_correct t mode s _ hx hy pos,vx,vy]
  intro pn _
  have fit := division_capacity t hx hy pn pos (by rw [vx]; exact coeff_bound _ _)
    (by rw [vy]; exact coeff_bound _ _) (exponent_range t fx fy).1
  have le := Nat.pow_le_pow_right (n := B) (by decide) (show 66 ≤ 68 by decide)
  exact ⟨Nat.lt_of_lt_of_le fit.1 le,Nat.le_trans (Nat.le_of_lt fit.2) le⟩

theorem div_spec (t : Format) (mode : RoundMode) (u v : Nat) :
    div t mode u v = ieeeDiv t mode u v := by
  have inf : t.inf ≠ 0 := by cases t <;> decide
  simp only [div,ieeeDiv,mantissa_eq,exponent_eq,nan_inputs t (mag_fit t u) (mag_fit t v)]
  generalize mag t u = x
  generalize mag t v = y
  split
  · rfl
  split
  · repeat' first | rfl | split | omega
  split
  · rw [if_neg (by omega : y ≠ t.inf)]
  split
  · rw [if_neg (by omega : x ≠ 0)]
  split
  · split
    · rfl
    have z := (coeff_zero t x).mpr (by omega)
    rw [ieeeRound,if_pos z]
  · rw [if_neg (by omega : y ≠ t.inf)]
    exact finite_div t mode _ (by omega) (by omega) (by omega)

def arithmetic (t : Format) (mode : RoundMode) (op : Fin 4) (u v : Nat) : Result :=
  if op.val < 2 then
    add t mode (signBit t u) (signBit t v != decide (op.val = 1)) (mag t u) (mag t v)
  else if op.val = 2 then mul t mode u v else div t mode u v

theorem addition (t : Format) (mode : RoundMode) (u v : Nat) :
    arithmetic t mode 0 u v = ieeeAdd t mode u v := by
  simp [arithmetic,ieeeAdd,add_spec t mode _ _ (mag_fit t u) (mag_fit t v)]

theorem subtraction (t : Format) (mode : RoundMode) (u v : Nat) :
    arithmetic t mode 1 u v = ieeeSub t mode u v := by
  simp [arithmetic,ieeeSub,add_spec t mode _ _ (mag_fit t u) (mag_fit t v)]

def cmpEq (sx sy : Bool) (x y : Nat) :=
  decide ((sx = sy ∧ x = y) ∨ (x = 0 ∧ y = 0))

def cmpLt (sx sy : Bool) (x y : Nat) :=
  !cmpEq sx sy x y && (if sx != sy then sx else if sx then decide (y < x) else decide (x < y))

def predicate (t : Format) (op : Pred) (u v : Nat) : Result :=
  let sx := signBit t u
  let sy := signBit t v
  let x := mag t u
  let y := mag t v
  if x > t.inf ∨ y > t.inf then
    let code := op.toCtorIdx
    ⟨if code = 1 ∨ code = 6 then 1 else 0,
      if signaling t x || signaling t y || decide (2 ≤ code ∧ code ≤ 5) then 1 else 0⟩
  else
    let eq := cmpEq sx sy x y
    let lt := cmpLt sx sy x y
    ⟨(match op with
      | .eq => eq | .ne => !eq | .lt => lt | .le => lt || eq
      | .gt => !lt && !eq | .ge => !lt | .unordered => false).toNat,0⟩

theorem cmp_values (t : Format) (sx sy : Bool) (x y : Nat) :
    let a := asInt sx (rank t x)
    let b := asInt sy (rank t y)
    cmpEq sx sy x y = decide (a = b) ∧ cmpLt sx sy x y = decide (a < b) := by
  have := rank_order t x y
  have := rank_zero t x
  have := rank_zero t y
  constructor <;> apply Bool.eq_iff_iff.mpr <;>
    cases sx <;> cases sy <;> simp [cmpEq,cmpLt,asInt] <;> omega

theorem predicate_spec (t : Format) (op : Pred) (u v : Nat) :
    predicate t op u v = ieeeCmp t op u v := by
  simp only [predicate,ieeeCmp,signaling_eq t (mag_fit _ u),signaling_eq t (mag_fit _ v)]
  split
  · cases op <;> simp [Pred.toCtorIdx,INVALID,or_assoc]
  · rw [(cmp_values t _ _ _ _).1,(cmp_values t _ _ _ _).2]
    generalize asInt _ _ = a
    generalize asInt _ _ = b
    cases op <;> first | rfl | (congr 2; apply Bool.eq_iff_iff.mpr; simp <;> omega)

end Dual.Runtime
