-- SPDX-License-Identifier: Apache-2.0
import StdlibMath
import DecimalProof

namespace Dual.Math
open IEEE Runtime
set_option exponentiation.threshold 8192

theorem large_scale (t : Format) (mode : RoundMode) (s : Bool) {x : Nat} (fx : x < t.inf)
    (px : 0 < x) (n : Int) (big : 2200 ≤ n) :
    ieeeRound t mode s (coeff t x) 1 (power t x+n) = overflow t mode s := by
  have nz : 0 < coeff t x := by have := coeff_zero t x; omega
  have lo := (finite_fields t fx).1.2.1
  have h := format_bounds t
  have high : (t.bias:Int) < bin t (coeff t x) 1 (power t x+n) := by
    rw [bin,binade_one nz]; omega
  simp only [ieeeRound,if_neg (Nat.ne_of_gt nz),roundGrid,high,true_or,if_true]

theorem small_scale (t : Format) (mode : RoundMode) (s : Bool) {x : Nat} (fx : x < t.inf)
    (px : 0 < x) (n : Int) (tiny : n ≤ -2200) :
    ieeeRound t mode s (coeff t x) 1 (power t x+n) =
      finish t mode s t.low ⟨0,true,false,false⟩ := by
  have nz : 0 < coeff t x := by have := coeff_zero t x; omega
  have hi := (finite_fields t fx).1.2.2.1
  have h := format_bounds t
  have bound := coeff_bound t x
  have bits := (Nat.log2_lt (Nat.ne_of_gt nz)).mpr bound
  have low : bin t (coeff t x) 1 (power t x+n) = t.low := by
    rw [bin,binade_one nz]; apply Int.max_eq_left; unfold Format.low; omega
  let e := scale t (coeff t x) 1 (power t x+n)
  have le : e ≤ -54 := by unfold e scale; rw [low]; unfold Format.low; omega
  have den : 2^54 ≤ 2^(-e).toNat := Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < scaledDen 1 e := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have eq : exactParts (scaledNum (coeff t x) e) (scaledDen 1 e) = ⟨0,true,false,false⟩ := by
    simp only [exactParts,scaledNum,scaledDen,show e.toNat = 0 by omega,Nat.pow_zero,
      Nat.one_mul,Nat.mul_one,Nat.div_eq_of_lt (show coeff t x < 2^(-e).toNat by omega),
      Nat.mod_eq_of_lt (show coeff t x < 2^(-e).toNat by omega)]
    simp [Nat.ne_of_gt nz,show ¬2^(-e).toNat < 2*coeff t x by omega,
      show 2^(-e).toNat ≠ 2*coeff t x by omega]
  rw [ieeeRound,if_neg (Nat.ne_of_gt nz)]
  dsimp only
  rw [← finish_spec t mode s (bin t (coeff t x) 1 (power t x+n)) (Int.le_max_left _ _) _ _ pos
    (scaled_bounds t nz (by decide : 0 < 1) (power t x+n)).1,eq,low]

theorem scalbn_correct (t : Format) (mode : RoundMode) (s : Bool) {x : Nat}
    (fx : x < t.inf) (n : Int) :
    pack t mode s (initNat (mantissa t x)) (init 1)
      (exponent t x + max (-2200) (min 2200 n)) =
    ieeeRound t mode s (coeff t x) 1 (power t x+n) := by
  rw [mantissa_eq,exponent_eq]
  obtain ⟨val,ok⟩ := initNat_spec (Nat.lt_trans (coeff_bound t x) (by decide : 2^53 < (2:Nat)^64))
  rw [pack_one _ _ _ _ ok,val]
  by_cases z : x = 0
  · simp [z,ieeeRound,(coeff_zero t 0).mpr rfl]
  by_cases hi : n > 2200
  · rw [large_scale _ _ _ fx (by omega) _ (by omega),large_scale _ _ _ fx (by omega) n (by omega)]
  by_cases lo : n < -2200
  · rw [small_scale _ _ _ fx (by omega) _ (by omega),small_scale _ _ _ fx (by omega) n (by omega)]
  rw [show max (-2200) (min 2200 n) = n by omega]

def integerUnit (t : Format) := 2^(-t.emin).toNat

-- Remove the fraction by clearing the low significand bits.
def truncMag (t : Format) (x : Nat) :=
  let e := power t x
  if e+(t.f:Int) < 0 then 0 else if e ≥ 0 then x
  else x - (x &&& (2^(-e).toNat-1))

theorem trunc_exact (t : Format) {x : Nat} (fx : x < t.inf) :
    truncMag t x < t.inf ∧
    rank t (truncMag t x) = rank t x / integerUnit t * integerUnit t := by
  obtain ⟨rep,enc,_⟩ := finite_fields t fx
  have pos := (format_bounds t).1
  have emin : t.emin < -(t.f:Int) := by cases t <;> decide
  let j := (power t x-t.emin).toNat
  have jlow := rep.2.1
  unfold truncMag
  dsimp only
  split
  · rename_i low
    have sm := Nat.mul_lt_mul_of_pos_right rep.1 (Nat.two_pow_pos j)
    rw [Format.unit,← Nat.pow_succ',← Nat.pow_add] at sm
    have le := Nat.pow_le_pow_right (n := 2) (by decide)
      (show t.f+1+j ≤ (-t.emin).toNat by unfold j; omega)
    rw [Nat.div_eq_of_lt (show rank t x < integerUnit t from Nat.lt_of_lt_of_le sm le),
        (rank_zero t 0).mpr rfl,Nat.zero_mul]
    exact ⟨by omega,rfl⟩
  split
  · rename_i ge
    have dv : integerUnit t ∣ rank t x := by
      unfold rank liftTo integerUnit
      exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) (Nat.dvd_mul_left _ _)
    exact ⟨fx,Nat.mul_div_cancel' dv |>.symm.trans (Nat.mul_comm ..)⟩
  rename_i low neg
  let k := (-power t x).toNat
  have kd : k ≤ t.f := by unfold k; omega
  have d : 2^k ∣ t.unit := Nat.pow_dvd_pow _ kd
  have xmod : x % 2^k = coeff t x % 2^k := by
    conv => lhs; rw [← enc,Nat.add_comm]
    obtain ⟨i,eq⟩ := d
    rw [eq,Nat.mul_comm (2^k) i,← Nat.mul_assoc,Nat.add_mul_mod_self_right]
  let c := coeff t x - coeff t x%2^k
  have cval : c = coeff t x/2^k*2^k := by
    have h := Nat.mod_add_div (coeff t x) (2^k)
    rw [Nat.mul_comm (2^k)] at h
    unfold c; omega
  have cl : t.unit ≤ c := by
    have l : t.unit ≤ coeff t x := by unfold Representable at rep; omega
    rw [cval]
    obtain ⟨i,eq⟩ := d
    rw [eq,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr
      (by rw [Nat.mul_comm,← eq]; exact l))
  have cr : Representable t c (power t x) :=
    ⟨Nat.lt_of_le_of_lt (Nat.sub_le ..) rep.1,jlow,rep.2.2.1,by omega⟩
  obtain ⟨lt,cf,ef,_⟩ := encoding_fields t cr
  rw [Nat.and_two_pow_sub_one_eq_mod,xmod,
    show x-coeff t x%2^k = j*t.unit+c by unfold j c; have := Nat.mod_le (coeff t x) (2^k); omega]
  refine ⟨lt,?_⟩
  unfold rank liftTo
  rw [cf,ef,cval]
  have unitEq : integerUnit t = 2^k*2^j := by
    rw [integerUnit,← Nat.pow_add]; congr 1; unfold k j; omega
  rw [unitEq,Nat.mul_div_mul_right _ _ (Nat.two_pow_pos j),Nat.mul_assoc]

def integral (mode : RoundMode) (awayTie s : Bool) (a b : Nat) :=
  let q := a/b
  let d := a%b
  if d = 0 then q
  else if mode = .up then q+(!s).toNat
  else if mode = .down then q+s.toNat
  else if mode = .towardZero then q
  else if 2*d > b ∨ (2*d = b ∧ (awayTie ∨ q%2 = 1)) then q+1 else q

theorem integral_correct (mode : RoundMode) (s : Bool) (a b : Nat) (pos : 0 < b) :
    integral mode false s a b = nearest mode s a b := by
  rw [nearest,← bump_spec _ _ _ _ pos]
  cases mode <;> cases s <;> by_cases z : a%b = 0 <;>
    simp [integral,bump,away,exactParts,z] <;>
      (generalize h : (decide (b < 2*(a%b)) || decide (b = 2*(a%b)) && decide (a/b%2 = 1)) = flag; cases flag <;> simp at h ⊢ <;> omega)

theorem round_away (s : Bool) (a b : Nat) :
    integral .nearestEven true s a b =
      a/b+(decide (a%b ≠ 0 ∧ b ≤ 2*(a%b))).toNat := by
  simp [integral]
  by_cases z : a%b = 0
  · simp [z]
  by_cases h : b ≤ 2*(a%b)
  · simp [z,h,show b < 2*(a%b) ∨ 2*(a%b) = b by omega]
  · simp [z,h,show ¬b < 2*(a%b) by omega,show 2*(a%b) ≠ b by omega]

theorem small_integer (t : Format) {m : Nat} (le : m ≤ 2*t.unit) :
    Exact t (m*integerUnit t) := by
  have u := (format_bounds t).1
  by_cases eq : m = 2*t.unit
  · have h : Representable t t.unit 1 := by unfold Representable; cases t <;> decide
    obtain ⟨lt,c,e,_⟩ := encoding_fields t h
    refine ⟨_,lt,?_⟩
    rw [rank,liftTo,c,e,eq,integerUnit,show (1-t.emin).toNat = (-t.emin).toNat+1 by
      have : t.emin ≤ 0 := by cases t <;> decide
      omega,Nat.pow_succ]
    ac_rfl
  · have h : Representable t (2*t.unit-1) 0 := by unfold Representable; cases t <;> decide
    obtain ⟨lt,c,e,_⟩ := encoding_fields t h
    apply exact_multiple t lt
    · rw [rank,liftTo,c,e,Int.zero_sub]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [e,Int.zero_sub]
      exact Nat.dvd_mul_left _ _

theorem modf_correct (t : Format) (r : RoundMode) (s : Bool) {x : Nat} (fx : x < t.inf) :
    let a := rank t x
    let d := integerUnit t
    ∃ y < t.inf, rank t y = a%d ∧ a = rank t (truncMag t x)+rank t y ∧
      ieeeRound t r s (a%d) 1 t.emin = ⟨signed t s y,0⟩ := by
  have pos : 0 < integerUnit t := Nat.two_pow_pos _
  obtain ⟨one,fo,hone⟩ := small_integer t (m := 1) (by have := (format_bounds t).1; omega)
  rw [Nat.one_mul] at hone
  have pn : 0 < one := by have := rank_zero t one; omega
  have h := (aligned_remainder t fx fo pn).1
  rw [hone] at h
  obtain ⟨y,fy,eq⟩ := h
  refine ⟨y,fy,eq,?_,?_⟩
  · rw [(trunc_exact t fx).2,eq,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  · rw [← eq,exact_round _ _ _ fy]

theorem fractional_bound (t : Format) {x : Nat} (fx : x < t.inf)
    (frac : rank t x % integerUnit t ≠ 0) : rank t x / integerUnit t < 2*t.unit := by
  have lt : power t x < 0 := by
    apply Int.lt_of_not_ge; intro ge
    apply frac
    apply Nat.mod_eq_zero_of_dvd
    unfold integerUnit rank liftTo
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) (Nat.dvd_mul_left _ _)
  rw [Nat.div_lt_iff_lt_mul (show 0 < integerUnit t from Nat.two_pow_pos _)]
  have l := Nat.mul_lt_mul_of_pos_right (finite_fields t fx).1.1
    (Nat.two_pow_pos (power t x-t.emin).toNat)
  exact Nat.lt_of_lt_of_le l (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

def roundedInt (t : Format) (r : RoundMode) (ties s : Bool) (x : Nat) :=
  integral r ties s (rank t x) (integerUnit t)

theorem integral_exact (t : Format) (r : RoundMode) (ties s : Bool) {x : Nat} (fx : x < t.inf) :
    let i := roundedInt t r ties s x
    ∃ v < t.inf, rank t v = i*integerUnit t ∧
      ieeeRound t r s (i*integerUnit t) 1 t.emin = ⟨signed t s v,0⟩ := by
  have exactI : Exact t (roundedInt t r ties s x*integerUnit t) := by
    by_cases z : rank t x%integerUnit t = 0
    · exact ⟨truncMag t x,(trunc_exact t fx).1,by
        simp only [roundedInt,integral,z,if_true,(trunc_exact t fx).2]⟩
    apply small_integer
    have := fractional_bound t fx z
    simp only [roundedInt,integral,if_neg z]
    cases s <;> simp <;> repeat' first | omega | split
  obtain ⟨v,fv,hv⟩ := exactI
  refine ⟨v,fv,hv,?_⟩
  rw [← hv,exact_round _ _ _ fv]

theorem floor_ceil (a b : Nat) (pos : 0 < b) (s : Bool) :
    let x := asInt s a
    let d := asInt s (integral .down false s a b)
    let u := asInt s (integral .up false s a b)
    d*b ≤ x ∧ x < (d+1)*b ∧ (u-1)*b < x ∧ x ≤ u*b := by
  have h := Nat.mod_add_div a b
  rw [Nat.mul_comm b] at h
  have l := Nat.mod_lt a pos
  cases s <;> by_cases z : a%b = 0 <;>
    simp [asInt,integral,z,Int.add_mul,Int.sub_mul,Int.neg_mul] <;> omega

def roundResult (t : Format) (r : RoundMode) (s exact : Bool) (x : Nat) :=
  let i := roundedInt t r false s x
  let v := ieeeRound t r s (i*integerUnit t) 1 t.emin
  IEEE.Result.mk v.bits (if exact ∧ rank t x % integerUnit t ≠ 0 then INEXACT else 0)

theorem rint_nearbyint (t : Format) (r : RoundMode) (s : Bool) {x : Nat} (fx : x < t.inf) :
    let i := nearest r s (rank t x) (integerUnit t)
    ∃ v < t.inf, rank t v = i*integerUnit t ∧
      roundResult t r s false x = ⟨signed t s v,0⟩ ∧
      roundResult t r s true x = ⟨signed t s v,if v ≠ x then INEXACT else 0⟩ := by
  obtain ⟨v,fv,eq,bits⟩ := integral_exact t r false s fx
  have pos : 0 < integerUnit t := Nat.two_pow_pos _
  simp only [roundedInt,integral_correct _ _ _ _ pos] at eq bits
  have exactV : v = x ↔ rank t x%integerUnit t = 0 := by
    rw [← (rank_order t v x).2,eq,lost_spec _ _ _ _ pos]
  exact ⟨v,fv,eq,by simp [roundResult,roundedInt,integral_correct _ _ _ _ pos,bits],
    by simp [roundResult,roundedInt,integral_correct _ _ _ _ pos,bits,exactV,Ne]⟩

def checked (z : Int) : Int × Nat :=
  if z ≥ 2^63 ∨ z < -(2^63) then (-(2^63),INVALID) else (z,0)

theorem long_rounding (t : Format) (r : RoundMode) (s : Bool) (x : Nat) (away : Bool) :
    let i := if away then roundedInt t .nearestEven true s x else roundedInt t r false s x
    let z := asInt s i
    checked z = if intRange .i64 true z then (z,0) else (-(2^63),INVALID) := by
  dsimp only
  simp only [checked,intRange,Width.bits,if_true]
  repeat' first | rfl | omega | split

-- Shifting all powers into a common unit does not change either rounded field.
theorem rank_round (t : Format) (r : RoundMode) (s : Bool) (m : Nat) {e : Int} (lo : t.emin ≤ e) :
    ieeeRound t r s m 1 e =
      ieeeRound t r s (m*2^(e-t.emin).toNat) 1 t.emin := by
  rw [Decimal.rational_round _ _ _ _ _ e (by decide),
      Decimal.rational_round _ _ _ _ _ t.emin (by decide)]
  apply Decimal.ratio_cancel _ _ _ _ _ _ _ (by simp [scaledDen,Nat.two_pow_pos])
    (by simp [scaledDen,Nat.two_pow_pos])
  simp only [scaledNum,scaledDen,Nat.one_mul,Nat.mul_assoc,← Nat.pow_add]
  rw [show e.toNat+(-t.emin).toNat = (e-t.emin).toNat+(t.emin.toNat+(-e).toNat) by omega,Nat.add_assoc]

def intLog (t : Format) (x : Nat) : Int × Nat :=
  if x ≥ t.inf ∨ x = 0 then (if x = 0 then -(2^31) else 2^31-1,INVALID)
  else (ilogb t x,0)

theorem ilogb_correct (t : Format) (x : Nat) :
    intLog t x = if x = 0 then (-(2^31),INVALID) else if t.inf ≤ x then (2^31-1,INVALID)
      else (t.emin+(rank t x).log2,0) := by
  by_cases z : x = 0
  · simp [intLog,z]
  by_cases h : t.inf ≤ x
  · simp [intLog,z,h]
  have pos := Nat.pos_of_ne_zero z
  have fin := Nat.lt_of_not_ge h
  obtain ⟨lo,hi⟩ := rank_binade t pos fin
  have nz : rank t x ≠ 0 := by rw [Ne,rank_zero]; exact z
  have low := (normalized t pos fin).2.2.2.1
  have upper := (Nat.log2_lt nz).mpr hi
  have lower : ¬(rank t x).log2 < (ilogb t x-t.emin).toNat :=
    fun lt => Nat.not_lt.mpr lo ((Nat.log2_lt nz).mp lt)
  simp only [intLog,ge_iff_le,h,z,or_self,↓reduceIte]
  congr 1
  omega

def logB (t : Format) (r : RoundMode) (u : Nat) : IEEE.Result :=
  let x := mag t u
  if t.inf < x then ⟨u,0⟩ else if x = t.inf then ⟨t.inf,0⟩
  else if x = 0 then ⟨signed t true t.inf,DIVBYZERO⟩
  else ieeeRound t r (decide (ilogb t x < 0)) (ilogb t x).natAbs 1 0

theorem logb_correct (t : Format) (r : RoundMode) (u : Nat) :
    let x := mag t u
    let z := logB t r u
    if t.inf < x then z = IEEE.Result.mk u 0 else if x = t.inf then z = IEEE.Result.mk t.inf 0
    else if x = 0 then z = IEEE.Result.mk (signed t true t.inf) DIVBYZERO
    else z.flags = 0 ∧ mag t z.bits < t.inf ∧ value t z.bits = ilogb t x * (integerUnit t : Int) := by
  simp only [logB]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  have fin : mag t u < t.inf := by omega
  obtain ⟨_,_,_,lo,hi⟩ := normalized t (by omega) fin
  have bound : (ilogb t (mag t u)).natAbs ≤ 2*t.unit := by
    have := format_bounds t
    have : 1074 ≤ 2*t.unit := by cases t <;> decide
    omega
  obtain ⟨x,fx,eq⟩ := small_integer t bound
  have l : t.emin ≤ 0 := by cases t <;> decide
  have p := signed_parts (decide (ilogb t (mag t u) < 0)) (Nat.lt_trans fx (special_fit t).2.1)
  rw [rank_round _ _ _ _ l,Int.zero_sub]
  unfold integerUnit at eq
  rw [← eq,exact_round _ _ _ fx]
  simp only [value,p.1,p.2,eq,integerUnit,Int.natCast_mul,asInt,decide_eq_true_eq]
  split
  · rw [← Int.neg_mul,show -(↑(ilogb t (mag t u)).natAbs : Int) = ilogb t (mag t u) by omega]
    exact ⟨trivial,fx,rfl⟩
  · rw [show ((ilogb t (mag t u)).natAbs : Int) = ilogb t (mag t u) by omega]
    exact ⟨trivial,fx,rfl⟩


-- One binary32 subnormal unit is 2^925 binary64 subnormal units.
theorem widen_rank (r : RoundMode) (u : Nat) (fin : mag .f32 u < Format.f32.inf) :
    let w := ieeeCast .f32 .f64 r u
    w.flags = 0 ∧ mag .f64 w.bits < Format.f64.inf ∧ signBit .f64 w.bits = signBit .f32 u ∧
      rank .f64 (mag .f64 w.bits) = rank .f32 (mag .f32 u)*2^925 := by
  obtain ⟨j,rep,eq⟩ := widening_exact r (signBit .f32 u) (finite_fields _ fin).1
  obtain ⟨lt,m,e,_⟩ := encoding_fields _ rep
  obtain ⟨s,x,_⟩ := signed_parts (signBit .f32 u) (Nat.lt_trans lt (special_fit _).2.1)
  simp only [ieeeCast,if_neg (Nat.not_lt_of_ge (Nat.le_of_lt fin)),if_neg (Nat.ne_of_lt fin),eq,
    encodeFinite,s,x,lt,m,e,rank,liftTo,Nat.mul_assoc,← Nat.pow_add,true_and]
  have lo := rep.2.1
  have hi := (finite_fields _ fin).1.2.1
  congr 2
  simp only [Format.emin,Format.low,Format.f,Format.bias] at *
  omega

theorem nexttowardf_direction (r : RoundMode) (u v : Nat) (fin : mag .f32 u < Format.f32.inf) :
    let w := (ieeeCast .f32 .f64 r u).bits
    let x := value .f32 u * 2^925
    let y := value .f64 v
    (value .f64 w < y ↔ x < y) ∧ (value .f64 w = y ↔ x = y) ∧
      (value .f64 w ≠ y →
        let z := stepBits .f32 (signBit .f32 u) (mag .f32 u) (decide (value .f64 w < y))
        mag .f32 z ≤ Format.f32.inf ∧
        key .f32 z = key .f32 u + (if x < y then 1 else -1) ∧
        stepFlags .f32 z = (if mag .f32 z = Format.f32.inf then OVERFLOW + INEXACT
          else if mag .f32 z < Format.f32.unit then UNDERFLOW + INEXACT else 0)) := by
  obtain ⟨_,_,s,eq⟩ := widen_rank r u fin
  have scaled : value .f64 (ieeeCast .f32 .f64 r u).bits = value .f32 u * 2^925 := by
    simp only [value,s,eq,asInt,Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int]
    split <;> simp [Int.neg_mul]
  simp only [scaled,true_and,iff_self]
  intro _
  have a := step_adjacent .f32 (signBit .f32 u) (Nat.le_of_lt fin)
    (decide (value .f32 u * 2^925 < value .f64 v)) (fun h => (Nat.ne_of_lt fin h).elim)
  exact ⟨a.1,by simpa only [key,decide_eq_true_eq] using a.2,step_flags _ _ a.1⟩

theorem narrow_equal (r : RoundMode) (u v : Nat) (fin : mag .f32 u < Format.f32.inf)
    (eq : value .f64 (ieeeCast .f32 .f64 r u).bits = value .f64 v) :
    ieeeCast .f64 .f32 r v = ⟨signed .f32 (signBit .f64 v) (mag .f32 u),0⟩ := by
  let w := (ieeeCast .f32 .f64 r u).bits
  have same : mag .f64 v = mag .f64 w := by
    apply (rank_order .f64 _ _).2.mp
    change value .f64 w = _ at eq
    unfold value at eq
    cases a : signBit .f64 w <;> cases b : signBit .f64 v <;> simp [a,b,asInt] at eq <;> omega
  obtain ⟨_,fw,_,scale⟩ := widen_rank r u fin
  rw [← same] at fw scale
  rw [ieeeCast,if_neg (Nat.not_lt_of_ge (Nat.le_of_lt fw)),if_neg (Nat.ne_of_lt fw)]
  rw [Decimal.rational_round _ _ _ _ _ _ (by decide),
      ← exact_round _ r _ fin,Decimal.rational_round _ _ _ _ _ Format.f32.emin (by decide)]
  apply Decimal.ratio_cancel _ _ _ _ _ _ _ (by simp [scaledDen,Nat.two_pow_pos])
    (by simp [scaledDen,Nat.two_pow_pos])
  have le := (finite_fields _ fw).1.2.1
  change _ = rank .f32 (mag .f32 u)*2^925 at scale
  unfold rank at scale
  unfold liftTo at scale
  simp only [scaledNum,scaledDen,Nat.one_mul,show Format.f32.emin.toNat = 0 by decide,Nat.pow_zero,Nat.mul_one]
  apply Nat.mul_right_cancel (Nat.two_pow_pos 925)
  rw [Nat.mul_right_comm (rank .f32 _) _ (2^925)]
  unfold rank liftTo
  rw [← scale]
  simp only [Nat.mul_assoc,← Nat.pow_add]
  congr 2
  simp only [Format.emin,Format.low,Format.f,Format.bias] at *
  omega

def remainderOp (t : Format) (r : RoundMode) (u v : Nat) (near : Bool) : IEEE.Result × Int :=
  let x := mag t u
  let y := mag t v
  if t.inf < x ∨ t.inf < y then (ieeeAdd t r u v,0)
  else if y = 0 ∨ x = t.inf then (invalid t,0)
  else if y = t.inf ∨ x = 0 then (⟨u,0⟩,0)
  else reduce t r (signBit t u) (signBit t v) x y near

theorem remainder_correct (t : Format) (r : RoundMode) (u v : Nat) (near : Bool) :
    let x := mag t u
    let y := mag t v
    let out := remainderOp t r u v near
    if t.inf < x ∨ t.inf < y then out = (propagate t x y,0)
    else if y = 0 ∨ x = t.inf then out = (invalid t,0)
    else if y = t.inf ∨ x = 0 then out = (⟨u,0⟩,0)
    else
      let q := nearest (if near then .nearestEven else .towardZero) false (rank t x) (rank t y)
      let z := (rank t x : Int) - ↑(rank t y*q)
      ∃ m < t.inf, rank t m = z.natAbs ∧
        out = (⟨signed t (signBit t u != decide (z < 0)) m,0⟩,
          asInt (signBit t u != signBit t v) (q%128)) := by
  simp only [remainderOp]
  split
  · rename_i nan; simp only [ieeeAdd,addSigns,if_pos nan]
  split
  · rfl
  split
  · rfl
  exact remquo_correct t r _ _ (by omega) (by omega) (by omega) near

end Dual.Math
