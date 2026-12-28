-- SPDX-License-Identifier: Apache-2.0
import FloatBounds

namespace Dual.Runtime
open IEEE
set_option exponentiation.threshold 4096

def change (t dst : Format) (mode : RoundMode) (u : Nat) : Result :=
  let x := mag t u
  let s := signBit t u
  if x > t.inf then ⟨dst.nan,if signaling t x then 1 else 0⟩
  else if x = t.inf then ⟨signed dst s dst.inf,0⟩
  else pack dst mode s (initNat (mantissa t x)) (init 1) (exponent t x)

theorem change_spec (t dst : Format) (mode : RoundMode) (u : Nat) :
    change t dst mode u = ieeeCast t dst mode u := by
  simp only [change,ieeeCast,signaling_eq t (mag_fit t u),exponent_eq,mantissa_eq,
    pack_one _ _ _ _ (init_coeff _ _).2,(init_coeff _ _).1]

def intSign (w : Width) (sg : Bool) (x : Nat) :=
  sg && decide (x / 2^(w.bits-1) % 2 = 1)

def unsign (w : Width) (s : Bool) (x : Nat) :=
  if s then (2^64-x) % 2^w.bits else x

def fromInt (t : Format) (mode : RoundMode) (w : Width) (sg : Bool) (x : Nat) :=
  let s := intSign w sg x
  pack t mode s (initNat (unsign w s x)) (init 1) 0

theorem unsign_spec (w : Width) (sg : Bool) {x : Nat} (h : x < 2^w.bits) :
    let s := intSign w sg x
    let z := intValue w sg x
    s = decide (z < 0) ∧ unsign w s x = z.natAbs ∧ unsign w s x < 2^64 := by
  cases w <;> cases sg <;> simp [intSign,intValue,unsign,Width.bits] at * <;>
    repeat' first | omega | split

theorem from_int_spec (t : Format) (mode : RoundMode) (w : Width) (sg : Bool) {x : Nat}
    (h : x < 2^w.bits) : fromInt t mode w sg x = ieeeFromInt t mode w sg x := by
  obtain ⟨sign,abs,lt⟩ := unsign_spec w sg h
  obtain ⟨v,inv⟩ := initNat_spec lt
  unfold fromInt ieeeFromInt
  dsimp only
  rw [pack_one _ _ _ _ inv,v,abs,sign]

def limit (w : Width) (sg s : Bool) : Nat :=
  if sg then 2^(w.bits-1) - (if s then 0 else 1)
  else if s then 0 else if w = .i64 then 18446744073709551615 else 2^w.bits-1

def intResult (w : Width) (s : Bool) (m : Nat) (loss : Bool) : Result :=
  ⟨unsign w s m,if loss then 16 else 0⟩

def toInt (t : Format) (w : Width) (sg : Bool) (u : Nat) : Result :=
  let s := signBit t u
  let x := mag t u
  let e := exponent t x
  let m := mantissa t x
  let l := limit w sg s
  if e ≥ 0 then
    if e ≥ 64 ∨ m > l/2^e.toNat then ⟨0,1⟩
    else intResult w s (m*2^e.toNat) false
  else
    let n := if e ≤ -64 then 0 else m/2^(-e).toNat
    if n > l then ⟨0,1⟩
    else intResult w s n (decide (m ≠ 0 ∧ (e ≤ -64 ∨ n*2^(-e).toNat ≠ m)))

theorem limit_spec (w : Width) (sg s : Bool) (n : Nat) :
    (intRange w sg (asInt s n) ↔ n ≤ limit w sg s) ∧ limit w sg s < 2^64 ∧
    (n ≤ limit w sg s → intBits w (asInt s n) = unsign w s n) := by
  cases w <;> cases sg <;> cases s <;>
    simp [asInt,limit,intRange,intBits,unsign,Width.bits] <;> omega

theorem exponent_large (t : Format) {x : Nat} (h : t.inf ≤ x) : 64 ≤ power t x := by
  cases t <;> simp only [power,Format.inf,Format.emax,Format.unit,Format.f,Format.bias] at * <;>
    omega

theorem exponent_nonzero (t : Format) (x : Nat) (h : 0 ≤ power t x) :
    0 < coeff t x := by
  have := coeff_zero t x
  by_cases z : x = 0
  · subst x
    cases t <;> simp [power,Format.f,Format.bias] at h
  · omega

theorem trunc_loss (m : Nat) (e : Int) (bound : m < 2^64) :
    let n := if e ≤ -64 then 0 else m/2^(-e).toNat
    n = m / 2^(-e).toNat ∧
    ((m ≠ 0 ∧ (e ≤ -64 ∨ n*2^(-e).toNat ≠ m)) ↔ m%2^(-e).toNat ≠ 0) := by
  have h := Nat.mod_add_div m (2^(-e).toNat)
  rw [Nat.mul_comm (2^_)] at h
  dsimp only
  split
  · have lt := Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide)
      (show 64 ≤ (-e).toNat by omega))
    rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
    omega
  · have z : m = 0 → m % 2^(-e).toNat = 0 := by intro e; rw [e,Nat.zero_mod]
    omega

theorem to_int_spec (t : Format) (w : Width) (sg : Bool) (u : Nat) :
    toInt t w sg u = ieeeToInt t w sg u := by
  simp only [toInt,ieeeToInt,exponent_eq,mantissa_eq,scaledDen,scaledNum,Nat.one_mul]
  generalize mag t u = x
  generalize signBit t u = s
  have large := exponent_large t (x := x)
  have nz := exponent_nonzero t x
  have small := coeff_bound t x
  generalize power t x = e at *
  generalize coeff t x = m at *
  split
  · rw [show (-e).toNat = 0 by omega,Nat.pow_zero,Nat.div_one,Nat.mod_one]
    obtain ⟨range,fit,bits⟩ := limit_spec w sg s (m*2^e.toNat)
    simp only [range]
    have check := Nat.le_div_iff_mul_le (Nat.two_pow_pos e.toNat)
      (x := m) (y := limit w sg s)
    have big : 64 ≤ e → limit w sg s < m*2^e.toNat := by
      intro high
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show 64 ≤ e.toNat by omega)
      have := Nat.le_mul_of_pos_left (2^e.toNat) (nz (by omega))
      omega
    split
    · rw [if_neg (by omega : ¬(x < t.inf ∧ m*2^e.toNat ≤ limit w sg s))]
    · have ok : m*2^e.toNat ≤ limit w sg s := by omega
      rw [if_pos (And.intro (by omega : x < t.inf) ok),bits ok]; rfl
  · rw [show e.toNat = 0 by omega,Nat.pow_zero,Nat.mul_one]
    obtain ⟨range,_,bits⟩ := limit_spec w sg s (m/2^(-e).toNat)
    obtain ⟨n,loss⟩ := trunc_loss m e (by omega)
    simp only [range]
    rw [n] at loss
    simp only [loss,n]
    split
    · rw [if_neg (by omega : ¬(x < t.inf ∧ m/2^(-e).toNat ≤ limit w sg s))]
    · have ok : m/2^(-e).toNat ≤ limit w sg s := by omega
      rw [if_pos (And.intro (by omega : x < t.inf) ok),bits ok]
      simp [intResult,INEXACT,decide_eq_true_eq]

theorem nearest_exact (mode : RoundMode) (s : Bool) (a : Nat) : nearest mode s a 1 = a := by
  cases mode <;> simp [nearest,upper] <;> omega

theorem widening_exact (mode : RoundMode) (s : Bool) {m : Nat} {e : Int}
    (h : Representable .f32 m e) :
    ∃ j : Nat, Representable .f64 (m*2^j) (e-j) ∧
      ieeeRound .f64 mode s m 1 e = ⟨encodeFinite .f64 s (m*2^j) (e-j),0⟩ := by
  simp only [Representable,Format.unit,Format.emin,Format.low,Format.f,Format.bias] at h
  by_cases z : m = 0
  · subst m
    refine ⟨(e+1074).toNat,?_,?_⟩
    · simp [Representable,Format.unit,Format.emin,Format.low,Format.f,Format.bias]; omega
    · simp only [ieeeRound,if_pos rfl,encodeFinite,Format.emin,Format.low,Format.f,Format.bias,
        show e-((e+1074).toNat : Int) = -1074 by omega,Nat.zero_mul]
      rfl
  have l : m.log2 < 24 := (Nat.log2_lt z).mpr (by omega)
  let j := 52-m.log2
  have je : m.log2+j = 52 := by unfold j; omega
  have lower : 2^52 ≤ m*2^j := by
    have k := Nat.mul_le_mul_right (2^j) (Nat.log2_self_le z)
    rw [← Nat.pow_add,je] at k
    exact k
  have upper : m*2^j < 2^53 := by
    have k := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := m)) (Nat.two_pow_pos j)
    rw [← Nat.pow_add,show m.log2+1+j = 53 by omega] at k
    exact k
  refine ⟨j,?_,?_⟩
  · simp only [Representable,Format.unit,Format.emin,Format.low,Format.f,Format.bias]; omega
  · have b : bin .f64 m 1 e = m.log2 + e := by
      rw [bin,binade_one (Nat.pos_of_ne_zero z)]
      apply Int.max_eq_right
      simp only [Format.low,Format.bias]; omega
    have sc : scale .f64 m 1 e = (j : Int) := by rw [scale,b,Format.f]; omega
    simp only [ieeeRound,if_neg z,sc,b,scaledNum,scaledDen,show (j : Int).toNat = j by omega,
      show (-(j : Int)).toNat = 0 by omega,Nat.pow_zero,Nat.one_mul,roundGrid,nearest_exact,
      Format.bias,Format.unit,Format.f,Nat.mul_one,if_true]
    split
    · omega
    · rw [show (m.log2 : Int)+e-(52 : Nat) = e-j by omega]

theorem widening_lossless (mode : RoundMode) (u : Nat) (h : mag .f32 u < Format.f32.inf) :
    let v := mag .f32 u
    let m := coeff .f32 v
    let e := power .f32 v
    let r := change .f32 .f64 mode u
    r.flags = 0 ∧ ∃ j : Nat,
      decode .f64 (BitVec.ofNat 64 r.bits) =
        if m = 0 then .zero (signBit .f32 u)
        else .finite (signBit .f32 u) (m*2^j) (e-j) := by
  obtain ⟨j,rep,eq⟩ := widening_exact mode (signBit .f32 u) (finite_fields .f32 h).1
  simp only [change_spec,ieeeCast,if_neg (Nat.not_lt_of_ge (Nat.le_of_lt h)),
    if_neg (Nat.ne_of_lt h),eq,true_and]
  exact ⟨j,by simpa [Nat.mul_eq_zero,Nat.ne_of_gt (Nat.two_pow_pos _)] using
    decode_encodeFinite (signBit .f32 u) rep⟩

end Dual.Runtime
