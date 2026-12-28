-- SPDX-License-Identifier: Apache-2.0
import Std

namespace Dual.IEEE

set_option exponentiation.threshold 4096

inductive Format where
  | f32 | f64
  deriving DecidableEq, Repr

def Format.f : Format → Nat | .f32 => 23 | .f64 => 52
def Format.bias : Format → Nat | .f32 => 127 | .f64 => 1023
def Format.emax (t : Format) := 2*t.bias+1
def Format.unit (t : Format) := 2^t.f
def Format.inf (t : Format) := t.emax*t.unit
def Format.sign (t : Format) := (t.emax+1)*t.unit
def Format.nan (t : Format) := t.inf+t.unit/2
def Format.low (t : Format) : Int := 1-(t.bias : Int)
def Format.emin (t : Format) : Int := t.low - t.f
def Format.width : Format → Nat | .f32 => 32 | .f64 => 64

theorem format_bounds (t : Format) :
    0 < t.unit ∧ t.f ≤ 52 ∧ t.unit ≤ 2^52 ∧ t.low ≤ 0 ∧ t.bias ≤ 1023 ∧
    t.emin ≥ -1074 ∧ t.inf < t.sign ∧ 2*t.sign = 2^t.width ∧ t.width ≤ 64 := by
  cases t <;> decide

inductive RoundMode where
  | nearestEven | down | up | towardZero
  deriving DecidableEq, Repr

def modeOf (n : Nat) : RoundMode :=
  match n with | 0 => .nearestEven | 1 => .down | 2 => .up | _ => .towardZero

abbrev INVALID : Nat := 1
abbrev DIVBYZERO : Nat := 2
abbrev OVERFLOW : Nat := 4
abbrev UNDERFLOW : Nat := 8
abbrev INEXACT : Nat := 16

structure Result where
  bits : Nat
  flags : Nat := 0
  deriving DecidableEq, Repr

inductive IEEEVal where
  | zero (negative : Bool)
  | finite (negative : Bool) (num : Nat) (exp : Int)
  | inf (negative : Bool)
  | qnan | snan
  deriving DecidableEq, Repr

def signed (t : Format) (s : Bool) (x : Nat) := (if s then t.sign else 0) + x

def signBit (t : Format) (x : Nat) := decide ((x / t.sign) % 2 = 1)

def mag (t : Format) (x : Nat) := x % t.sign

def coeff (t : Format) (x : Nat) :=
  x % t.unit + if x / t.unit = 0 then 0 else t.unit

def power (t : Format) (x : Nat) : Int :=
  (max 1 (x / t.unit) : Nat) - (t.bias : Int) - t.f

def decodeNat (t : Format) (bits : Nat) : IEEEVal :=
  let s := signBit t bits
  let x := mag t bits
  if x = 0 then .zero s
  else if x < t.inf then .finite s (coeff t x) (power t x)
  else if x = t.inf then .inf s
  else if x < t.nan then .snan else .qnan

def decode (t : Format) (x : BitVec 64) := decodeNat t x.toNat

def encodeFinite (t : Format) (s : Bool) (m : Nat) (e : Int) :=
  signed t s ((e-t.emin).toNat*t.unit + m)

def Representable (t : Format) (m : Nat) (e : Int) :=
  m < 2*t.unit ∧ t.emin ≤ e ∧ e ≤ (t.bias : Int)-t.f ∧ (m < t.unit → e = t.emin)

theorem signed_parts {t : Format} {x : Nat} (s : Bool) (h : x < t.sign) :
    signBit t (signed t s x) = s ∧ mag t (signed t s x) = x ∧ signed t s x < 2^64 := by
  have cap : 2*t.sign ≤ 2^64 := by
    have k := format_bounds t
    rw [k.2.2.2.2.2.2.2.1]
    exact Nat.pow_le_pow_right (by decide) k.2.2.2.2.2.2.2.2
  have p : 0 < t.sign := by omega
  cases s
  · simp [signed,mag,signBit,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]; omega
  · simp [signed,mag,signBit,Nat.add_div_left _ p,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]; omega

theorem finite_fields (t : Format) {x : Nat} (h : x < t.inf) :
    Representable t (coeff t x) (power t x) ∧
    (power t x-t.emin).toNat*t.unit + coeff t x = x ∧
    (coeff t x = 0 ↔ x = 0) := by
  cases t <;> simp only [Representable,coeff,power,Format.emin,Format.low,Format.inf,
    Format.emax,Format.bias,Format.f,Format.unit] at * <;>
    split <;> omega

theorem encoding_fields (t : Format) {m : Nat} {e : Int} (h : Representable t m e) :
    let x := (e-t.emin).toNat*t.unit + m
    x < t.inf ∧ coeff t x = m ∧ power t x = e ∧ (x = 0 ↔ m = 0) := by
  cases t <;> simp only [Representable,coeff,power,Format.emin,Format.low,Format.inf,
    Format.emax,Format.bias,Format.f,Format.unit] at * <;>
    split <;> omega

theorem decode_encodeFinite {t : Format} {m : Nat} {e : Int} (s : Bool)
    (h : Representable t m e) :
    decode t (BitVec.ofNat 64 (encodeFinite t s m e)) =
      if m = 0 then .zero s else .finite s m e := by
  obtain ⟨lt,c,p,z⟩ := encoding_fields t h
  obtain ⟨hs,hx,fit⟩ := signed_parts s (Nat.lt_trans lt (format_bounds t).2.2.2.2.2.2.1)
  simp only [decode,encodeFinite,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,decodeNat,
    hs,hx,z,if_pos lt,c,p]

theorem encodeFinite_decode (t : Format) (x : BitVec 64)
    (fit : x.toNat < 2^t.width) (h : mag t x.toNat < t.inf) :
    let v := mag t x.toNat
    Representable t (coeff t v) (power t v) ∧
    encodeFinite t (signBit t x.toNat) (coeff t v) (power t v) = x.toNat := by
  obtain ⟨r,eq,_⟩ := finite_fields t h
  refine ⟨r,?_⟩
  simp only [encodeFinite,eq]
  simp only [signed,signBit,mag,decide_eq_true_eq]
  cases t <;> simp only [Format.width,Format.sign,Format.unit,Format.emax,Format.bias,Format.f] at * <;>
    split <;> omega

-- The rational n/d has binade floor(log2(n/d)). Scaling by d.log2+1
-- makes the integer quotient nonzero without comparing operand lengths.
def binade (n d : Nat) : Int :=
  let k := d.log2 + 1
  ((n*2^k/d).log2 : Int) - k

def scaledNum (n : Nat) (s : Int) := n * 2^s.toNat
def scaledDen (d : Nat) (s : Int) := d * 2^(-s).toNat

def ratioLT (n d : Nat) (k : Int) := scaledNum n (-k) < scaledDen d (-k)

theorem cross (n d a b c l : Nat) (h : a+l = c+b) :
    n*2^a < d*2^b ↔ n*2^c < d*2^l := by
  have left := Nat.mul_lt_mul_right (b := n*2^a) (c := d*2^b) (Nat.two_pow_pos l)
  have right := Nat.mul_lt_mul_right (b := n*2^c) (c := d*2^l) (Nat.two_pow_pos b)
  simp only [Nat.mul_assoc,← Nat.pow_add,h,Nat.add_comm l b] at left right
  exact left.symm.trans right

theorem scale_lt (n d : Nat) (s : Int) (j : Nat) :
    scaledNum n s < scaledDen d s * 2^j ↔ ratioLT n d ((j : Int)-s) := by
  simp only [scaledNum,scaledDen,ratioLT,Int.neg_neg,Nat.mul_assoc,← Nat.pow_add]
  apply cross; omega

theorem binade_spec {n d : Nat} (hn : 0 < n) (hd : 0 < d) (k : Int) :
    ratioLT n d k ↔ binade n d < k := by
  let b := d.log2+1
  have lt : d < 2^b := Nat.lt_log2_self
  have le := Nat.le_mul_of_pos_left (2^b) hn
  have pos : n*2^b/d ≠ 0 := by
    have : 1 ≤ n*2^b/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
    omega
  change _ ↔ ((n*2^b/d).log2 : Int)-b < k
  by_cases sign : 0 ≤ k+b
  · have h : ratioLT n d k ↔ n*2^b < d*2^(k+b).toNat := by
      simp only [ratioLT,scaledNum,scaledDen,Int.neg_neg]
      apply cross; omega
    rw [h,Nat.mul_comm d,← Nat.div_lt_iff_lt_mul hd,← Nat.log2_lt pos]
    omega
  · simp only [ratioLT,scaledNum,scaledDen,Int.neg_neg,show k.toNat = 0 by omega,
      Nat.pow_zero,Nat.mul_one]
    have he := Nat.pow_le_pow_right (n := 2) (by decide) (show b ≤ (-k).toNat by omega)
    have := Nat.le_mul_of_pos_left (2^(-k).toNat) hn
    omega

def bin (t : Format) (n d : Nat) (e : Int) := max t.low (binade n d + e)
def scale (t : Format) (n d : Nat) (e : Int) := e - bin t n d e + t.f

theorem scaled_bounds (t : Format) {n d : Nat} (hn : 0 < n) (hd : 0 < d) (e : Int) :
    let a := scaledNum n (scale t n d e)
    let b := scaledDen d (scale t n d e)
    a < b * 2^(t.f+1) ∧ (t.low < bin t n d e → b*t.unit ≤ a) := by
  refine ⟨(scale_lt ..).mpr ((binade_spec hn hd _).mpr ?_),fun lt => ?_⟩
  · simp only [scale,bin,Int.natCast_add,Int.natCast_one]; omega
  · apply Nat.le_of_not_lt
    rw [Format.unit,scale_lt,binade_spec hn hd]
    unfold scale bin at *
    omega

-- Distances are measured in numerator units on the exact target grid.
def upper (mode : RoundMode) (sign : Bool) (a b : Nat) : Bool :=
  let lo := a/b
  let left := a - lo*b
  let right := (lo+1)*b - a
  match mode with
  | .nearestEven => decide (right < left ∨ (left = right ∧ lo%2 = 1))
  | .down => sign && decide (lo*b ≠ a)
  | .up => !sign && decide (lo*b ≠ a)
  | .towardZero => false

def nearest (mode : RoundMode) (sign : Bool) (a b : Nat) :=
  a/b + (upper mode sign a b).toNat

theorem bracket (a : Nat) {b : Nat} (hb : 0 < b) :
    a/b*b ≤ a ∧ a < (a/b+1)*b :=
  ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)⟩

def overflow (t : Format) (mode : RoundMode) (s : Bool) : Result :=
  let inf := match mode with
    | .nearestEven => true | .up => !s | .down => s | .towardZero => false
  ⟨signed t s (if inf then t.inf else t.inf-1), OVERFLOW + INEXACT⟩

def roundGrid (t : Format) (mode : RoundMode) (s : Bool) (k : Int) (a b : Nat) : Result :=
  let m := nearest mode s a b
  if (t.bias : Int) < k ∨ (k = t.bias ∧ 2*t.unit ≤ m) then overflow t mode s
  else
    let bits := encodeFinite t s m (k-t.f)
    let flags := if m*b = a then 0 else if m < t.unit then UNDERFLOW + INEXACT else INEXACT
    ⟨bits,flags⟩

def ieeeRound (t : Format) (mode : RoundMode) (s : Bool) (n d : Nat) (e : Int) : Result :=
  if n = 0 then ⟨signed t s 0,0⟩
  else
    let shift := scale t n d e
    roundGrid t mode s (bin t n d e) (scaledNum n shift) (scaledDen d shift)

def asInt (s : Bool) (n : Nat) : Int := if s then -(n : Int) else n

def liftTo (t : Format) (x : Nat) (base : Int) :=
  coeff t x * 2^(power t x - base).toNat

def signal (t : Format) (x : Nat) := decide (t.inf < x ∧ x < t.nan)
def invalid (t : Format) : Result := ⟨t.nan,INVALID⟩
def propagate (t : Format) (x y : Nat) : Result :=
  ⟨t.nan,if signal t x || signal t y then INVALID else 0⟩

def sumExact (t : Format) (mode : RoundMode) (sx sy : Bool) (x y : Nat) : Result :=
  let e := min (power t x) (power t y)
  let z := asInt sx (liftTo t x e) + asInt sy (liftTo t y e)
  let neg := if z = 0 then (if sx = sy then sx else decide (mode = .down)) else decide (z < 0)
  ieeeRound t mode neg z.natAbs 1 e

def addSigns (t : Format) (mode : RoundMode) (sx sy : Bool) (x y : Nat) : Result :=
  if x > t.inf ∨ y > t.inf then propagate t x y
  else if x = t.inf ∧ y = t.inf ∧ sx ≠ sy then invalid t
  else if x = t.inf then ⟨signed t sx t.inf,0⟩
  else if y = t.inf then ⟨signed t sy t.inf,0⟩
  else sumExact t mode sx sy x y

def ieeeAdd (t : Format) (mode : RoundMode) (x y : Nat) :=
  addSigns t mode (signBit t x) (signBit t y) (mag t x) (mag t y)

def ieeeSub (t : Format) (mode : RoundMode) (x y : Nat) :=
  addSigns t mode (signBit t x) (!signBit t y) (mag t x) (mag t y)

def ieeeMul (t : Format) (mode : RoundMode) (u v : Nat) : Result :=
  let x := mag t u
  let y := mag t v
  let s := signBit t u != signBit t v
  if x > t.inf ∨ y > t.inf then propagate t x y
  else if x = t.inf ∨ y = t.inf then
    if x = 0 ∨ y = 0 then invalid t else ⟨signed t s t.inf,0⟩
  else ieeeRound t mode s (coeff t x * coeff t y) 1 (power t x + power t y)

def ieeeDiv (t : Format) (mode : RoundMode) (u v : Nat) : Result :=
  let x := mag t u
  let y := mag t v
  let s := signBit t u != signBit t v
  if x > t.inf ∨ y > t.inf then propagate t x y
  else if x = t.inf then
    if y = t.inf then invalid t else ⟨signed t s t.inf,0⟩
  else if y = 0 then
    if x = 0 then invalid t else ⟨signed t s t.inf,DIVBYZERO⟩
  else if y = t.inf then ⟨signed t s 0,0⟩
  else ieeeRound t mode s (coeff t x) (coeff t y) (power t x - power t y)

inductive Pred where
  | eq | ne | lt | le | gt | ge | unordered
  deriving DecidableEq, Repr

-- In units of the smallest subnormal all magnitudes are integers.
-- Infinity is represented by the next power of two beyond the finite range.
def rank (t : Format) (x : Nat) := liftTo t x t.emin

def ieeeCmp (t : Format) (op : Pred) (u v : Nat) : Result :=
  let x := mag t u
  let y := mag t v
  let a := asInt (signBit t u) (rank t x)
  let b := asInt (signBit t v) (rank t y)
  if x > t.inf ∨ y > t.inf then
    let ordered := op ≠ .eq ∧ op ≠ .ne ∧ op ≠ .unordered
    ⟨if op = .ne ∨ op = .unordered then 1 else 0,
      if signal t x ∨ signal t y ∨ ordered then INVALID else 0⟩
  else ⟨(match op with
    | .eq => decide (a = b) | .ne => decide (a ≠ b)
    | .lt => decide (a < b) | .le => decide (a ≤ b)
    | .gt => decide (a > b) | .ge => decide (a ≥ b)
    | .unordered => false).toNat,0⟩

def ieeeCast (t dst : Format) (mode : RoundMode) (x : Nat) : Result :=
  let s := signBit t x
  let m := mag t x
  if t.inf < m then ⟨dst.nan,if signal t m then INVALID else 0⟩
  else if m = t.inf then ⟨signed dst s dst.inf,0⟩
  else ieeeRound dst mode s (coeff t m) 1 (power t m)

inductive Width where
  | i32 | i64
  deriving DecidableEq, Repr

def Width.bits : Width → Nat | .i32 => 32 | .i64 => 64

def intValue (w : Width) (sg : Bool) (x : Nat) : Int :=
  if sg ∧ 2^(w.bits-1) ≤ x then (x : Int) - (2^w.bits : Nat) else x

def ieeeFromInt (t : Format) (mode : RoundMode) (w : Width) (sg : Bool) (x : Nat) : Result :=
  let z := intValue w sg x
  ieeeRound t mode (decide (z < 0)) z.natAbs 1 0

def intRange (w : Width) (sg : Bool) (z : Int) :=
  if sg then -(2^(w.bits-1) : Int) ≤ z ∧ z < 2^(w.bits-1)
  else 0 ≤ z ∧ z < 2^w.bits

instance (w : Width) (sg : Bool) (z : Int) : Decidable (intRange w sg z) := by
  unfold intRange; split <;> infer_instance

def intBits (w : Width) (z : Int) := (z % (2^w.bits : Int)).toNat

def ieeeToInt (t : Format) (w : Width) (sg : Bool) (u : Nat) : Result :=
  let x := mag t u
  let n := scaledNum (coeff t x) (power t x)
  let d := scaledDen 1 (power t x)
  let z := asInt (signBit t u) (n/d)
  if x < t.inf ∧ intRange w sg z then
    ⟨intBits w z,if n%d = 0 then 0 else INEXACT⟩
  else ⟨0,INVALID⟩

theorem signed_fit (t : Format) (s : Bool) {x : Nat} (h : x < t.sign) :
    signed t s x < 2^t.width := by
  have k := (format_bounds t).2.2.2.2.2.2.2.1
  unfold signed; split <;> omega

theorem special_fit (t : Format) :
    t.nan < 2^t.width ∧ t.inf < t.sign ∧ 0 < t.sign := by cases t <;> decide

theorem nearest_bound (t : Format) (mode : RoundMode) (s : Bool)
    {a b : Nat} (pos : 0 < b) (lt : a < b * 2^(t.f+1)) :
    nearest mode s a b ≤ 2*t.unit := by
  have u : a/b < 2^(t.f+1) := (Nat.div_lt_iff_lt_mul pos).mpr
    (by rw [Nat.mul_comm]; exact lt)
  rw [Nat.pow_succ'] at u
  unfold nearest Format.unit
  cases upper mode s a b <;> simp <;> omega

theorem round_fit (t : Format) (mode : RoundMode) (s : Bool) (n d : Nat) (e : Int)
    (hd : 0 < d) : (ieeeRound t mode s n d e).bits < 2^t.width := by
  rw [ieeeRound]
  split
  · exact signed_fit _ _ (special_fit t).2.2
  have pn : 0 < n := by omega
  have le := nearest_bound t mode s (b := scaledDen d (scale t n d e)) (Nat.mul_pos hd (Nat.two_pow_pos _))
    (scaled_bounds t pn hd e).1
  have lo : t.low ≤ bin t n d e := Int.le_max_left _ _
  simp only [roundGrid]
  split
  · apply signed_fit
    have := (special_fit t).2.1
    have sm : t.inf-1 < t.sign := Nat.lt_of_le_of_lt (Nat.sub_le _ _) this
    cases mode <;> cases s <;> first | exact this | exact sm
  · apply signed_fit
    generalize nearest mode s _ _ = m at *
    generalize bin t n d e = k at *
    cases t <;> simp only [Format.sign,Format.emax,Format.bias,Format.unit,Format.low,
      Format.emin,Format.f] at * <;> omega

theorem add_fit (t : Format) (mode : RoundMode) (sx sy : Bool) (x y : Nat) :
    (addSigns t mode sx sy x y).bits < 2^t.width := by
  unfold addSigns
  repeat' first | split | exact (special_fit t).1 | exact signed_fit _ _ (special_fit t).2.1 |
    exact round_fit _ _ _ _ _ _ (by decide)

theorem mul_fit (t : Format) (mode : RoundMode) (x y : Nat) :
    (ieeeMul t mode x y).bits < 2^t.width := by
  simp only [ieeeMul]
  repeat' first | split | exact (special_fit t).1 | exact signed_fit _ _ (special_fit t).2.1 |
    exact round_fit _ _ _ _ _ _ (by decide)

theorem div_fit (t : Format) (mode : RoundMode) (x y : Nat) :
    (ieeeDiv t mode x y).bits < 2^t.width := by
  simp only [ieeeDiv]
  repeat' first | split | exact (special_fit t).1 | exact signed_fit _ _ (special_fit t).2.1 |
    exact signed_fit _ _ (special_fit t).2.2
  apply round_fit
  have h := (finite_fields t (x := mag t y) (by omega)).2.2
  omega

theorem cast_fit (t dst : Format) (mode : RoundMode) (x : Nat) :
    (ieeeCast t dst mode x).bits < 2^dst.width := by
  simp only [ieeeCast]
  repeat' first | split | exact (special_fit dst).1 | exact signed_fit _ _ (special_fit dst).2.1 |
    exact round_fit _ _ _ _ _ _ (by decide)

theorem toInt_fit (t : Format) (w : Width) (sg : Bool) (x : Nat) :
    (ieeeToInt t w sg x).bits < 2^w.bits := by
  simp only [ieeeToInt]
  split
  · simp only [intBits]
    generalize asInt _ _ = z
    cases w <;> simp only [Width.bits] <;> omega
  · exact Nat.two_pow_pos _

theorem cmp_fit (t : Format) (op : Pred) (x y : Nat) : (ieeeCmp t op x y).bits < 2^32 := by
  simp only [ieeeCmp]
  split
  · split <;> simp
  · have small : ∀ b : Bool, b.toNat < 2^32 := by intro b; cases b <;> decide
    exact small _

end Dual.IEEE
