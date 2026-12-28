-- SPDX-License-Identifier: Apache-2.0
import FloatOps
import RoundProof

namespace Dual.Math
open IEEE Runtime
set_option exponentiation.threshold 8192

-- Count the shifts used by ilogb, frexp and the square root.
def shifts (u : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,m => if m < u then shifts u k (m*2)+1 else 0

theorem normalize {u m k : Nat} (pos : 0 < m) (hi : m < 2*u) (enough : u ≤ m*2^k) :
    let j := shifts u k m
    j ≤ k ∧ u ≤ m*2^j ∧ m*2^j < 2*u := by
  induction k generalizing m with
  | zero => simp [shifts] at *; omega
  | succ k ih =>
    rw [shifts]
    split
    · rename_i small
      rw [Nat.pow_succ',← Nat.mul_assoc] at enough
      have := ih (m := m*2) (by omega) (by omega) enough
      simp only [Nat.pow_succ',← Nat.mul_assoc]
      omega
    · simp; omega

def shiftCount (t : Format) (x : Nat) := shifts t.unit t.f (coeff t x)
def normal (t : Format) (x : Nat) := coeff t x * 2^shiftCount t x
def ilogb (t : Format) (x : Nat) : Int := power t x+t.f-shiftCount t x

theorem normalized (t : Format) {x : Nat} (pos : 0 < x) (fin : x < t.inf) :
    shiftCount t x ≤ t.f ∧ t.unit ≤ normal t x ∧ normal t x < 2*t.unit ∧
    t.emin ≤ ilogb t x ∧ ilogb t x ≤ t.bias := by
  have r := (finite_fields t fin).1
  have pn : 0 < coeff t x := by have := coeff_zero t x; omega
  have h : shiftCount t x ≤ t.f ∧ t.unit ≤ normal t x ∧ normal t x < 2*t.unit :=
    normalize pn r.1 (Nat.le_mul_of_pos_left _ pn)
  unfold ilogb Representable at *
  exact ⟨h.1,h.2.1,h.2.2,by omega,by omega⟩

def frexp (t : Format) (s : Bool) (x : Nat) :=
  (encodeFinite t s (normal t x) (-1-(t.f : Int)),ilogb t x+1)

theorem frexp_exact (t : Format) (s : Bool) {x : Nat} (pos : 0 < x) (fin : x < t.inf) :
    let (bits,e) := frexp t s x
    let m := normal t x
    t.unit ≤ m ∧ m < 2*t.unit ∧
    decode t (BitVec.ofNat 64 bits) = .finite s m (-1-(t.f : Int)) ∧
    m = coeff t x * 2^(power t x - (e-1-t.f)).toNat := by
  obtain ⟨_,lo,hi,_,_⟩ := normalized t pos fin
  have r : Representable t (normal t x) (-1-(t.f : Int)) :=
    ⟨hi,by cases t <;> decide,by cases t <;> decide,by omega⟩
  have pn := (format_bounds t).1
  refine ⟨lo,hi,?_,?_⟩
  · rw [decode_encodeFinite _ r,if_neg (by omega)]
  · simp only [normal,ilogb]
    congr 2
    omega

def square (x : Nat) := x*x

theorem square_mono {x y : Nat} (h : x ≤ y) : square x ≤ square y := Nat.mul_le_mul h h

-- The next trial sets the highest undecided bit of the partial root.
def rootLoop (a : Nat) : Nat → Nat → Nat
  | 0,r => r
  | i+1,r =>
    let v := r+2^i
    rootLoop a i (if square v ≤ a then v else r)

theorem root_loop {a r i : Nat} (lo : square r ≤ a) (hi : a < square (r+2^i)) :
    let z := rootLoop a i r
    square z ≤ a ∧ a < square (z+1) := by
  induction i generalizing r with
  | zero => exact ⟨lo,hi⟩
  | succ i ih =>
    rw [rootLoop]
    dsimp only
    split
    · rename_i good
      rw [Nat.pow_succ,show r+2^i*2 = r+2^i+2^i by omega] at hi
      exact ih good hi
    · exact ih lo (by omega)

theorem root_bit (r i : Nat) (multiple : 2^(i+1) ∣ r) :
    r ||| 2^i = r+2^i := by
  obtain ⟨k,rfl⟩ := multiple
  exact (Nat.two_pow_add_eq_or_of_lt (show 2^i < 2^(i+1) by rw [Nat.pow_succ]; have := Nat.two_pow_pos i; omega) k).symm

def rootInput (t : Format) (x : Nat) :=
  let k := ilogb t x
  normal t x * 2^(k%2).toNat * t.unit

def rootExp (t : Format) (x : Nat) := ilogb t x / 2

theorem root_scale (t : Format) {x : Nat} (px : 0 < x) (fx : x < t.inf) :
    let k := rootExp t x
    let a := rootInput t x
    t.low ≤ k ∧ k < t.bias ∧ square t.unit ≤ a ∧ a < square (2*t.unit) ∧
    a = coeff t x * 2^(power t x - 2*(k-t.f)).toNat := by
  obtain ⟨j,l,h,lo,hi⟩ := normalized t px fx
  have u := (format_bounds t).1
  have bound : t.low ≤ rootExp t x ∧ rootExp t x < t.bias := by
    unfold rootExp
    cases t <;> simp only [Format.emin,Format.low,Format.f,Format.bias] at lo hi ⊢ <;> omega
  have even : (ilogb t x%2).toNat = 0 ∨ (ilogb t x%2).toNat = 1 := by omega
  have man : t.unit ≤ normal t x*2^(ilogb t x%2).toNat ∧
      normal t x*2^(ilogb t x%2).toNat < 4*t.unit := by
    rcases even with e|e <;> rw [e] <;> omega
  refine ⟨bound.1,bound.2,Nat.mul_le_mul_right _ man.1,?_,?_⟩
  · have hh := Nat.mul_lt_mul_of_pos_right man.2 u
    unfold rootInput square
    rw [show 2*t.unit*(2*t.unit) = 4*t.unit*t.unit by
      rw [show (4:Nat) = 2*2 by decide]; ac_rfl]
    exact hh
  · simp only [rootInput,normal,Format.unit,Nat.mul_assoc,← Nat.pow_add,rootExp,ilogb]
    congr 2
    omega

-- Four times a square cannot equal the odd square at a half-integer.
theorem no_root_tie (a r : Nat) :
    4*a ≠ square (2*r+1) := by
  simp only [square,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_left_comm r 2]
  omega

def rootUp (mode : RoundMode) (a r : Nat) :=
  decide (square r ≠ a ∧ (mode = .up ∨ mode = .nearestEven ∧ 4*a > square (2*r+1)))

def rootMantissa (t : Format) (mode : RoundMode) (x : Nat) :=
  let a := rootInput t x
  let r := rootLoop a (t.f+1) 0
  r + (rootUp mode a r).toNat

def rootFinite (t : Format) (mode : RoundMode) (x : Nat) : IEEE.Result :=
  let a := rootInput t x
  let r := rootLoop a (t.f+1) 0
  ⟨(rootExp t x+t.bias-1).toNat*t.unit+rootMantissa t mode x,
    if square r = a then 0 else INEXACT⟩

def RootChoice (mode : RoundMode) (a m : Nat) : Prop :=
  match mode with
  | .up => square (m-1) < a ∧ a ≤ square m
  | .down | .towardZero => square m ≤ a ∧ a < square (m+1)
  | .nearestEven => square (2*m-1) < 4*a ∧ 4*a < square (2*m+1)

theorem root_choice (mode : RoundMode) {a r : Nat} (pos : 0 < r)
    (lo : square r ≤ a) (hi : a < square (r+1)) :
    RootChoice mode a (r+(rootUp mode a r).toNat) := by
  have tie := no_root_tie a r
  have double (x : Nat) : square (2*x) = 4*square x := by
    unfold square; rw [show (4:Nat) = 2*2 by decide]; ac_rfl
  have prev : square (2*r-1) < 4*a := by
    have o := no_root_tie a (r-1)
    rw [show 2*(r-1)+1 = 2*r-1 by omega] at o
    have l := square_mono (show 2*r-1 ≤ 2*r by omega)
    rw [double] at l; omega
  have next : 4*a < square (2*(r+1)+1) := by
    have l := square_mono (show 2*(r+1) ≤ 2*(r+1)+1 by omega)
    rw [double] at l; omega
  have mid : 4*square r ≤ square (2*r+1) := by
    rw [← double]; exact square_mono (by omega)
  have previous : square (r-1) < square r := by
    have lt : r-1 < r := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt lt))
      (Nat.mul_lt_mul_of_pos_right lt pos)
  cases mode <;> by_cases eq : square r = a <;> by_cases high : square (2*r+1) < 4*a <;>
    simp [RootChoice,rootUp,eq,high,show 2*(r+1)-1 = 2*r+1 by omega] <;> omega

def RootSpec (t : Format) (mode : RoundMode) (x : Nat) (out : IEEE.Result) :=
  ∃ (k : Int) (m : Nat),
    t.low ≤ k ∧ k < t.bias ∧ t.unit ≤ m ∧ m ≤ 2*t.unit ∧
    0 ≤ power t x - 2*(k-t.f) ∧
    let a := coeff t x * 2^(power t x - 2*(k-t.f)).toNat
    RootChoice mode a m ∧
    out.flags = (if square m = a then 0 else INEXACT) ∧
    decode t (BitVec.ofNat 64 out.bits) =
      (if m = 2*t.unit then .finite false t.unit (k+1-t.f) else .finite false m (k-t.f))

theorem sqrt_finite (t : Format) (mode : RoundMode) {x : Nat} (px : 0 < x) (fx : x < t.inf) :
    RootSpec t mode x (rootFinite t mode x) := by
  obtain ⟨lo,hi,lb,ub,eq⟩ := root_scale t px fx
  let a := rootInput t x
  let r := rootLoop a (t.f+1) 0
  have h : square r ≤ a ∧ a < square (r+1) :=
    root_loop (by simp [square]) (by rw [Nat.zero_add,Nat.pow_succ']; exact ub)
  have l : t.unit ≤ r := by
    apply Classical.byContradiction; intro bad
    exact Nat.not_le_of_lt h.2 (Nat.le_trans (square_mono (by omega)) lb)
  have u : r < 2*t.unit := by
    apply Classical.byContradiction; intro bad
    exact Nat.not_le_of_lt ub (Nat.le_trans (square_mono (by omega : 2*t.unit ≤ r)) h.1)
  let m := r+(rootUp mode a r).toNat
  have pos := (format_bounds t).1
  have bounds : t.unit ≤ m ∧ m ≤ 2*t.unit := by
    unfold m; cases rootUp mode a r <;> simp <;> omega
  have exactness : square m = a ↔ square r = a := by
    by_cases e : square r = a
    · simp [m,rootUp,e]
    · unfold m; cases rootUp mode a r <;> simp <;> omega
  have enc := rounded_encoding (m := m) (k := rootExp t x) (t := t) false
    ⟨lo,fun _ => bounds.1,bounds.2⟩ (by omega)
  rw [if_neg (show m ≠ 0 by omega)] at enc
  have bits : (rootFinite t mode x).bits = encodeFinite t false m (rootExp t x-t.f) := by
    simp only [rootFinite,encodeFinite,signed,Bool.false_eq_true,↓reduceIte,Nat.zero_add,
      Format.emin,Format.low,show rootExp t x-t.f-(1-(t.bias:Int)-t.f) = rootExp t x+t.bias-1 by omega]
    rfl
  refine ⟨rootExp t x,m,lo,hi,bounds.1,bounds.2,?_,?_⟩
  · unfold rootExp ilogb; omega
  · dsimp only
    rw [← eq,bits,enc]
    refine ⟨root_choice mode (by omega : 0 < r) h.1 h.2,?_,rfl⟩
    change (if square r = a then 0 else INEXACT) = (if square m = a then 0 else INEXACT)
    simp only [exactness]

def sqrt (t : Format) (mode : RoundMode) (s : Bool) (x : Nat) : IEEE.Result :=
  if x = 0 ∨ (x = t.inf ∧ !s) then ⟨signed t s x,0⟩
  else if x > t.inf then ⟨t.nan,if signaling t x then INVALID else 0⟩
  else if s then invalid t else rootFinite t mode x

def SqrtSpec (t : Format) (mode : RoundMode) (u : Nat) (out : IEEE.Result) :=
  match decodeNat t u with
  | .zero s => out = IEEE.Result.mk (signed t s 0) 0
  | .inf false => out = IEEE.Result.mk (t.inf) 0
  | .finite false .. => RootSpec t mode (mag t u) out
  | .qnan => out = IEEE.Result.mk (t.nan) 0
  | _ => out = invalid t

theorem sqrt_correct (t : Format) (mode : RoundMode) (u : Nat) :
    SqrtSpec t mode u (sqrt t mode (signBit t u) (mag t u)) := by
  have h := mag_fit t u
  have inf : 0 < t.inf := by cases t <;> decide
  simp only [SqrtSpec,decodeNat,sqrt,signaling_eq t h,signal]
  generalize mag t u = x at *
  cases signBit t u <;> rcases Nat.lt_trichotomy x t.inf with lt|eq|gt
  all_goals first
    | subst x; simp [signed,invalid,signal,Nat.ne_of_gt inf]
    | by_cases z : x = 0 <;> simp [z,show x ≠ t.inf by omega,
        show ¬ t.inf < x by omega,lt,invalid] <;> exact sqrt_finite t mode (by omega) lt
    | by_cases sn : x < t.nan <;>
        simp [sn,show x ≠ 0 by omega,show x ≠ t.inf by omega,show ¬ x < t.inf by omega,
          gt,invalid]

def combineRound (t : Format) (mode : RoundMode) (s z : Bool) (a b : Nat) (e : Int) :=
  if s = z then ieeeRound t mode s (a+b) 1 e
  else if a = b then IEEE.Result.mk (if mode = .down then t.sign else 0) 0
  else if a < b then ieeeRound t mode z (b-a) 1 e else ieeeRound t mode s (a-b) 1 e

def exactSum (t : Format) (mode : RoundMode) (s z : Bool) (a b : Nat) (e : Int) :=
  let v := asInt s a + asInt z b
  let neg := if v = 0 then (if s = z then s else decide (mode = .down)) else decide (v < 0)
  ieeeRound t mode neg v.natAbs 1 e

theorem single_round (t : Format) (mode : RoundMode) (s z : Bool) (a b : Nat) (e : Int) :
    combineRound t mode s z a b e = exactSum t mode s z a b e := by
  cases s <;> cases z <;> simp only [combineRound,exactSum,asInt,Bool.false_eq_true,
    ↓reduceIte,not_false_eq_true]
  all_goals repeat' first
    | rfl
    | omega
    | (congr 1 <;> first | omega | apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega)
    | split
  all_goals try simp_all [signed]
  all_goals first | rfl | (congr 1 <;> first | omega | (apply Bool.eq_iff_iff.mpr; simp; omega)) | (simp [ieeeRound,signed])

def fused (t : Format) (mode : RoundMode) (s z : Bool) (x y w : Nat) :=
  let p := exponent t x+exponent t y
  let k := exponent t w
  let a := mantissa t x*mantissa t y
  let b := mantissa t w
  if p > k then combineRound t mode s z (a*2^(p-k).toNat) b k
  else combineRound t mode s z a (b*2^(k-p).toNat) p

def fmaReal (t : Format) (mode : RoundMode) (s z : Bool) (x y w : Nat) :=
  let p := power t x+power t y
  let e := min p (power t w)
  exactSum t mode s z (coeff t x*coeff t y*2^(p-e).toNat) (liftTo t w e) e

theorem fused_exact (t : Format) (mode : RoundMode) (s z : Bool) (x y w : Nat) :
    fused t mode s z x y w = fmaReal t mode s z x y w := by
  simp only [fused,fmaReal,exponent_eq,mantissa_eq,liftTo,single_round]
  split
  · rw [Int.min_eq_right (by omega)]; simp
  · rw [Int.min_eq_left (by omega)]; simp

theorem fused_capacity (t : Format) {x y w : Nat} (fx : x < t.inf) (fy : y < t.inf)
    (fw : w < t.inf) :
    let p := power t x+power t y
    let e := min p (power t w)
    coeff t x*coeff t y*2^(p-e).toNat + liftTo t w e < B^128 := by
  have ranges (u : Nat) (h : u < t.inf) : -1074 ≤ power t u ∧ power t u ≤ 971 := by
    have r := (finite_fields t h).1
    cases t <;> simp only [Representable,Format.emin,Format.low,Format.f,Format.bias] at r <;> omega
  have := ranges x fx
  have := ranges y fy
  have := ranges w fw
  let p := power t x + power t y
  let e := min p (power t w)
  have ac : coeff t x*coeff t y*2^(p-e).toNat ≤ (2^53*2^53)*2^3119 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt (coeff_bound t x)) (Nat.le_of_lt (coeff_bound t y)))
      (Nat.pow_le_pow_right (by decide) (by unfold e p; omega))
  have bc : liftTo t w e ≤ 2^53*2^3119 :=
    Nat.mul_le_mul (Nat.le_of_lt (coeff_bound t w))
      (Nat.pow_le_pow_right (by decide) (by unfold e p; omega))
  exact Nat.lt_of_le_of_lt (Nat.add_le_add ac bc) (by decide)

def fma (t : Format) (mode : RoundMode) (s z : Bool) (x y w : Nat) : IEEE.Result :=
  if (x = 0 ∧ y = t.inf) ∨ (y = 0 ∧ x = t.inf) ∨
      ((x = t.inf ∨ y = t.inf) ∧ x ≤ t.inf ∧ y ≤ t.inf ∧ w = t.inf ∧ s ≠ z) then invalid t
  else if x > t.inf ∨ y > t.inf ∨ w > t.inf then
    ⟨t.nan,if signaling t x || signaling t y || signaling t w then INVALID else 0⟩
  else if x = t.inf ∨ y = t.inf then ⟨signed t s t.inf,0⟩
  else if w = t.inf then ⟨signed t z t.inf,0⟩
  else fused t mode s z x y w

def fmaSpec (t : Format) (mode : RoundMode) (s z : Bool) (x y w : Nat) : IEEE.Result :=
  if (x = 0 ∧ y = t.inf) ∨ (y = 0 ∧ x = t.inf) then invalid t
  else if t.inf < x ∨ t.inf < y ∨ t.inf < w then
    ⟨t.nan,if signal t x || signal t y || signal t w then INVALID else 0⟩
  else if x = t.inf ∨ y = t.inf then
    if w = t.inf ∧ s ≠ z then invalid t else ⟨signed t s t.inf,0⟩
  else if w = t.inf then ⟨signed t z t.inf,0⟩
  else fmaReal t mode s z x y w

theorem fma_correct (t : Format) (mode : RoundMode) (u v a : Nat) :
    let s := signBit t u != signBit t v
    let z := signBit t a
    fma t mode s z (mag t u) (mag t v) (mag t a) =
      fmaSpec t mode s z (mag t u) (mag t v) (mag t a) := by
  simp only [fma,fmaSpec,signaling_eq t (mag_fit t u),signaling_eq t (mag_fit t v),
    signaling_eq t (mag_fit t a),fused_exact,gt_iff_lt]
  repeat' first | rfl | contradiction | omega | split
  all_goals
    rename_i h k l p q
    first
    | exact (q (by rcases h with a|b|c; exact (k (.inl a)).elim; exact (k (.inr b)).elim; exact c.2.2.2)).elim
    | exact (h (.inr (.inr ⟨l,by omega,by omega,q⟩))).elim

-- Exact representability in units of the smallest subnormal.
def Exact (t : Format) (a : Nat) :=
  ∃ x < t.inf, rank t x = a

theorem exact_multiple (t : Format) {x a : Nat} (fx : x < t.inf) (small : a ≤ rank t x)
    (dvd : 2^(power t x-t.emin).toNat ∣ a) : Exact t a := by
  obtain ⟨m,eq⟩ := dvd
  let k := (power t x-t.emin).toNat
  have le : m ≤ coeff t x := by
    rw [eq,Nat.mul_comm] at small
    exact (Nat.mul_le_mul_right_iff (Nat.two_pow_pos k)).mp small
  have h := (finite_fields t fx).1
  have fact : ∀ (i c : Nat), i ≤ k → c < 2*t.unit → a = c*2^i → Exact t a := by
    intro i
    induction i with
    | zero =>
      intro c _ cap he
      have rep : Representable t c t.emin :=
        ⟨cap,Int.le_refl _,by cases t <;> decide,fun _ => rfl⟩
      obtain ⟨lt,cf,ef,_⟩ := encoding_fields t rep
      exact ⟨_,lt,by rw [rank,liftTo,cf,ef,he,Int.sub_self]; rfl⟩
    | succ i ih =>
      intro c ik cap he
      by_cases low : c < t.unit
      · rw [Nat.pow_succ',← Nat.mul_assoc] at he
        exact ih _ (by omega) (by omega) he
      have p : (i: Int)+1 ≤ power t x-t.emin := by unfold k at *; omega
      have rep : Representable t c (t.emin+(i+1:Nat)) :=
        ⟨cap,by omega,by unfold Representable at h; omega,by omega⟩
      obtain ⟨lt,cf,ef,_⟩ := encoding_fields t rep
      exact ⟨_,lt,by rw [rank,liftTo,cf,ef,he]; congr 2; omega⟩
  exact fact k m (Nat.le_refl _) (Nat.lt_of_le_of_lt le h.1) (eq.trans (Nat.mul_comm ..))

theorem exact_round (t : Format) (r : RoundMode) (s : Bool) {x : Nat} (fx : x < t.inf) :
    ieeeRound t r s (rank t x) 1 t.emin = ⟨signed t s x,0⟩ := by
  obtain ⟨rep,enc,z⟩ := finite_fields t fx
  by_cases zero : x = 0
  · rw [ieeeRound,if_pos ((rank_zero t _).mpr zero),zero]
  have pn : 0 < rank t x := by have := rank_zero t x; omega
  have nz : coeff t x ≠ 0 := by omega
  let k := (power t x-t.emin).toNat
  let m := coeff t x
  have hi : (rank t x).log2 < t.f+k+1 := by
    rw [Nat.log2_lt (by omega),show t.f+k+1 = t.f+1+k by omega,Nat.pow_add,Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_right rep.1 (Nat.two_pow_pos k)
  have lo : 0 < k → t.f+k ≤ (rank t x).log2 := by
    intro hk
    apply Nat.le_of_not_lt
    rw [Nat.log2_lt (by omega),Nat.pow_add]
    have b : t.unit ≤ m := by
      unfold Representable at rep; unfold k m at *; omega
    exact Nat.not_lt_of_ge (Nat.mul_le_mul_right _ b)
  have be : bin t (rank t x) 1 t.emin = power t x+t.f := by
    rw [bin,binade_one pn]
    unfold k Format.emin at *
    unfold Representable Format.emin at rep
    omega
  have sc : scale t (rank t x) 1 t.emin = -(k:Int) := by
    rw [scale,be]; unfold Representable at rep; unfold k; omega
  have parts : nearest r s (rank t x) (2^k) = m := by
    unfold rank liftTo
    change nearest _ _ (m*2^k) (2^k) = _
    have p := Nat.two_pow_pos k
    rw [nearest,← bump_spec _ _ _ _ p]
    simp [bump,exactParts,Nat.mul_div_cancel _ p]
  simp only [ieeeRound,if_neg (Nat.ne_of_gt pn),sc,be,scaledNum,scaledDen,Int.neg_neg,
    show (-(k:Int)).toNat = 0 by omega,Nat.pow_zero,Nat.mul_one,Nat.one_mul,show (k:Int).toNat = k by omega,
    roundGrid,parts,Int.add_sub_cancel,encodeFinite]
  have fit : ¬((t.bias:Int) < power t x+t.f ∨ power t x+t.f = t.bias ∧ 2*t.unit ≤ m) := by
    unfold Representable at rep; unfold m; omega
  rw [if_neg fit,if_pos (show m*2^k = rank t x by rfl)]; unfold m; rw [enc]

theorem aligned_remainder (t : Format) {x y : Nat} (fx : x < t.inf) (fy : y < t.inf)
    (py : 0 < y) :
    let a := rank t x
    let b := rank t y
    Exact t (a%b) ∧ (b ≤ 2*(a%b) → Exact t (b-a%b)) := by
  have pos : 0 < rank t y := by have := rank_zero t y; omega
  have ord := rank_order t x y
  have dvd (u v : Nat) (le : u ≤ v) : 2^(power t u-t.emin).toNat ∣ rank t v := by
    have pw := (align_order t le).1
    unfold rank liftTo
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) (Nat.dvd_mul_left _ _)
  dsimp only
  by_cases small : x ≤ y
  · have d := (Nat.dvd_mod_iff (dvd x y small)).mpr (dvd x x (Nat.le_refl _))
    refine ⟨exact_multiple t fx (Nat.mod_le _ _) d,fun near => ?_⟩
    have := Nat.mod_le (rank t x) (rank t y)
    exact exact_multiple t fx (by omega) (Nat.dvd_sub (dvd x y small) d)
  · have d := (Nat.dvd_mod_iff (dvd y y (Nat.le_refl _))).mpr (dvd y x (by omega))
    exact ⟨exact_multiple t fy (Nat.le_of_lt (Nat.mod_lt _ pos)) d,
      fun _ => exact_multiple t fy (Nat.sub_le _ _) (Nat.dvd_sub (dvd y y (Nat.le_refl _)) d)⟩

def reduceLoop (b : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0,a,q => (a,q)
  | k+1,a,q =>
    let d := b*2^k
    if a ≥ d then reduceLoop b k (a-d) (2*q+1) else reduceLoop b k a (2*q)

theorem reduce_loop {a b k : Nat} (h : a < b*2^k) (q : Nat) :
    let (r,w) := reduceLoop b k a q
    r < b ∧ r+b*w = a+b*2^k*q := by
  induction k generalizing a q with
  | zero => simpa [reduceLoop] using h
  | succ k ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at h
    rw [reduceLoop]
    dsimp only
    split
    · rename_i ge
      have i := ih (a := a-b*2^k) (by omega) (2*q+1)
      rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc _ 2 q] at i
      rw [Nat.pow_succ,← Nat.mul_assoc]
      exact ⟨i.1,by have := i.2; omega⟩
    · have i := ih (a := a) (by omega) (2*q)
      rw [← Nat.mul_assoc _ 2 q] at i
      rw [Nat.pow_succ,← Nat.mul_assoc]
      exact i

theorem reduce_exact {a b k : Nat} (h : a < b*2^k) :
    reduceLoop b k a 0 = (a%b,a/b) := by
  obtain ⟨lt,eq⟩ := reduce_loop h 0
  simp only [Nat.mul_zero,Nat.add_zero] at eq
  have pos : 0 < b := by omega
  apply Prod.ext
  · simp only
    conv => rhs; rw [← eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  · simp only
    conv => rhs; rw [← eq,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt,Nat.zero_add]

def quotient (a b : Nat) (near : Bool) :=
  let (r,q) := reduceLoop b (a.log2+1) a 0
  if near && (2*r > b || (2*r == b && q%2 == 1)) then q+1 else q

theorem quotient_correct {a b : Nat} (pos : 0 < b) (near : Bool) :
    quotient a b near = nearest (if near then .nearestEven else .towardZero) false a b := by
  have h : a < b*2^(a.log2+1) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.le_mul_of_pos_left _ pos)
  rw [quotient,reduce_exact h,nearest,← bump_spec _ _ _ _ pos]
  cases near
  · simp [bump,away]
  · simp [bump,away,exactParts]
    generalize hb : (!decide (a%b = 0) && (decide (b < 2*(a%b)) || decide (b = 2*(a%b)) && decide (a/b%2 = 1))) = v
    cases v <;> simp at hb ⊢ <;> omega

theorem remquo_low (q : Nat) (s : Bool) :
    (asInt s (q%128)).natAbs%8 = q%8 ∧
    (asInt s (q%128) < 0 ↔ s ∧ q%128 ≠ 0) ∧
    (q%2^32)%128 = q%128 := by
  cases s <;> simp [asInt] <;> omega

theorem rank_binade (t : Format) {x : Nat} (px : 0 < x) (fx : x < t.inf) :
    let k := (ilogb t x - t.emin).toNat
    2^k ≤ rank t x ∧ rank t x < 2^(k+1) := by
  obtain ⟨j,lo,hi,emin,_⟩ := normalized t px fx
  let k := (ilogb t x - t.emin).toNat
  have id : rank t x*t.unit = normal t x*2^k := by
    have pw := (finite_fields t fx).1.2.1
    simp only [rank,liftTo,normal,Format.unit,Nat.mul_assoc,← Nat.pow_add]
    congr 2
    unfold k ilogb; omega
  have p := (format_bounds t).1
  have l := Nat.mul_le_mul_right (2^k) lo
  have u := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos k)
  rw [← id,Nat.mul_comm t.unit] at l
  rw [← id,show 2*t.unit*2^k = 2^(k+1)*t.unit by rw [Nat.pow_succ]; ac_rfl] at u
  exact ⟨(Nat.mul_le_mul_right_iff p).mp l,(Nat.mul_lt_mul_right p).mp u⟩

theorem reduction_count (t : Format) {x y : Nat} (px : 0 < x) (py : 0 < y)
    (fx : x < t.inf) (fy : y < t.inf) :
    reduceLoop (rank t y) (ilogb t x-ilogb t y+1).toNat (rank t x) 0 =
      (rank t x % rank t y,rank t x / rank t y) := by
  apply reduce_exact
  apply Nat.lt_of_lt_of_le (rank_binade t px fx).2
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (rank_binade t py fy).1)
  rw [← Nat.pow_add]
  have := (normalized t px fx).2.2.2.1
  have := (normalized t py fy).2.2.2.1
  exact Nat.pow_le_pow_right (by decide) (by omega)

def residual (a b : Nat) (near : Bool) : Int := (a:Int)-↑(b*quotient a b near)

theorem residue_exact (t : Format) {x y : Nat} (fx : x < t.inf) (fy : y < t.inf)
    (py : 0 < y) (near : Bool) :
    Exact t (residual (rank t x) (rank t y) near).natAbs := by
  obtain ⟨lo,hi⟩ := aligned_remainder t fx fy py
  have pos : 0 < rank t y := by have := rank_zero t y; omega
  generalize rank t x = a at *
  generalize rank t y = b at *
  have h : a < b*2^(a.log2+1) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.le_mul_of_pos_left _ pos)
  have := Nat.mod_add_div a b
  have := Nat.mod_lt a pos
  simp only [residual,quotient,reduce_exact h,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,beq_iff_eq]
  split
  · rw [Nat.mul_add,Nat.mul_one,show ((a:Int)-↑(b*(a/b)+b)).natAbs = b-a%b by omega]
    exact hi (by omega)
  · rw [show ((a:Int)-↑(b*(a/b))).natAbs = a%b by omega]
    exact lo

def reduce (t : Format) (mode : RoundMode) (sx sy : Bool) (x y : Nat) (near : Bool) :=
  let a := rank t x
  let b := rank t y
  let z := residual a b near
  (ieeeRound t mode (sx != decide (z < 0)) z.natAbs 1 t.emin,
    asInt (sx != sy) ((quotient a b near%2^32)%128))

theorem remquo_correct (t : Format) (mode : RoundMode) (sx sy : Bool) {x y : Nat}
    (fx : x < t.inf) (fy : y < t.inf) (py : 0 < y) (near : Bool) :
    let a := rank t x
    let b := rank t y
    let q := nearest (if near then .nearestEven else .towardZero) false a b
    let z := (a:Int)-↑(b*q)
    ∃ v < t.inf, rank t v = z.natAbs ∧
      reduce t mode sx sy x y near =
        (⟨signed t (sx != decide (z < 0)) v,0⟩,asInt (sx != sy) (q%128)) := by
  have pos : 0 < rank t y := by have := rank_zero t y; omega
  obtain ⟨v,fv,eq⟩ := residue_exact t fx fy py near
  dsimp only
  rw [← quotient_correct pos near]
  refine ⟨v,fv,eq,?_⟩
  simp only [reduce,(remquo_low _ (sx != sy)).2.2]
  rw [← eq,exact_round _ _ _ fv]
  rfl

def classCode (t : Format) (u : Nat) :=
  let x := u &&& (t.sign-1)
  if x > t.inf then 0 else if x = t.inf then 1 else if x = 0 then 4
  else if x >>> t.f ≠ 0 then 2 else 3

theorem clear_sign (t : Format) (u : Nat) :
    u &&& (t.sign-1) = mag t u := by
  have eq : t.sign = 2^(t.width-1) := by cases t <;> decide
  rw [mag,eq,Nat.and_two_pow_sub_one_eq_mod]

theorem classify_correct (t : Format) (u : Nat) :
    classCode t u = match decodeNat t u with
      | .zero _ => 4
      | .inf _ => 1
      | .qnan | .snan => 0
      | .finite _ m _ => if m < t.unit then 3 else 2 := by
  have p := (format_bounds t).1
  have inf : 0 < t.inf := by cases t <;> decide
  have := Nat.mod_lt (mag t u) p
  simp only [classCode,clear_sign,decodeNat,Nat.shiftRight_eq_div_pow,show 2^t.f = t.unit by rfl]
  generalize mag t u = x at *
  rcases Nat.lt_trichotomy x t.inf with lt|eq|gt
  · by_cases z : x = 0
    · simp [z,show 0 ≠ t.inf by omega]
    simp [lt,z,show ¬ x > t.inf by omega,show x ≠ t.inf by omega,coeff]
    by_cases e : x / t.unit = 0 <;> simp [e,this] <;> split <;> omega
  · simp [eq,show t.inf ≠ 0 by omega]
  · simp [gt,show x ≠ 0 by omega,show ¬ x < t.inf by omega,show x ≠ t.inf by omega]
    by_cases h : x < t.nan <;> simp [h]

theorem sign_correct (t : Format) (u : Nat) (fit : u < 2^t.width) :
    u >>> (t.width-1) = (signBit t u).toNat ∧ signed t (signBit t u) (mag t u) = u := by
  rw [Nat.shiftRight_eq_div_pow,show 2^(t.width-1) = t.sign by cases t <;> decide]
  have pos := (special_fit t).2.2
  have cap := (format_bounds t).2.2.2.2.2.2.2.1
  have lt : u/t.sign < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have div := Nat.mod_add_div u t.sign
  have := Nat.zero_le (u/t.sign)
  rcases show u/t.sign = 0 ∨ u/t.sign = 1 by omega with e|e <;>
    simp [signed,signBit,mag,e] at * <;> omega

theorem copysign_correct (t : Format) (x y : Nat) :
    (x &&& (t.sign-1)) ||| (if signBit t y then t.sign else 0) =
      signed t (signBit t y) (mag t x) := by
  have fit := mag_fit t x
  have eq : t.sign = 2^(t.width-1) := by cases t <;> decide
  rw [clear_sign,signed]
  split
  · have h := Nat.two_pow_add_eq_or_of_lt (eq ▸ fit : mag t x < 2^(t.width-1)) 1
    rw [← eq,Nat.mul_one] at h
    rw [Nat.or_comm,h]
  · simp

def extremum (t : Format) (maximum : Bool) (u v : Nat) :=
  let x := mag t u
  let y := mag t v
  let s := signBit t u
  let z := signBit t v
  if t.inf < y then u else if t.inf < x then v
  else if (if maximum then cmpLt z s y x else cmpLt s z x y) ||
    (cmpEq s z x y && s != maximum) then u else v

def value (t : Format) (u : Nat) := asInt (signBit t u) (rank t (mag t u))

theorem extrema_correct (t : Format) (maximum : Bool) (u v : Nat) :
    extremum t maximum u v =
      if t.inf < mag t v then u else if t.inf < mag t u then v
      else if value t u = value t v then (if signBit t u = maximum then v else u)
      else if maximum then (if value t v < value t u then u else v)
      else if value t u < value t v then u else v := by
  simp only [extremum,value,(cmp_values t _ _ _ _).1,(cmp_values t _ _ _ _).2,
    Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
  have h : signBit t u = true ∨ signBit t u = false := by cases signBit t u <;> simp
  rcases h with h|h <;> cases maximum <;> simp [h] <;> repeat' first | rfl | omega | split

def fdim (t : Format) (r : RoundMode) (u v : Nat) :=
  if mag t u > t.inf ∨ mag t v > t.inf then ieeeAdd t r u v
  else if cmpLt (signBit t v) (signBit t u) (mag t v) (mag t u) then ieeeSub t r u v
  else IEEE.Result.mk 0 0

theorem fdim_correct (t : Format) (r : RoundMode) (u v : Nat) :
    fdim t r u v =
    if mag t u > t.inf ∨ mag t v > t.inf then propagate t (mag t u) (mag t v)
    else if value t v < value t u then ieeeSub t r u v else ⟨0,0⟩ := by
  simp only [fdim,value,(cmp_values t _ _ _ _).2,decide_eq_true_eq]
  split
  · rename_i h; simp only [ieeeAdd,addSigns,if_pos h]
  · rfl

def stepBits (t : Format) (s : Bool) (x : Nat) (up : Bool) :=
  if x = 0 then signed t (!up) 1
  else if up != s then signed t s x+1 else signed t s x-1

def key (t : Format) (u : Nat) := asInt (signBit t u) (mag t u)

theorem step_adjacent (t : Format) (s : Bool) {x : Nat} (finite : x ≤ t.inf)
    (up : Bool) (room : x = t.inf → up = s) :
    let v := stepBits t s x up
    mag t v ≤ t.inf ∧ key t v = asInt s x + (if up then 1 else -1) := by
  have cap := (special_fit t).2.1
  have pos : 1 ≤ t.inf := by cases t <;> decide
  have parts (z : Bool) (n : Nat) (h : n ≤ t.inf) :
      mag t (signed t z n) ≤ t.inf ∧ key t (signed t z n) = asInt z n := by
    obtain ⟨a,b,_⟩ := signed_parts z (Nat.lt_of_le_of_lt h cap)
    simp [key,a,b,h]
  dsimp only
  by_cases zero : x = 0
  · rw [stepBits,if_pos zero]
    obtain ⟨a,b⟩ := parts (!up) 1 pos
    rw [b]; exact ⟨a,by cases up <;> cases s <;> simp [asInt,zero]⟩
  rw [stepBits,if_neg zero]
  split
  · rename_i h
    have lt : x+1 ≤ t.inf := by
      simp only [bne_iff_ne] at h
      exact Nat.lt_of_le_of_ne finite (fun eq => h (room eq))
    rw [show signed t s x+1 = signed t s (x+1) by unfold signed; omega]
    obtain ⟨a,b⟩ := parts s (x+1) lt
    rw [b]
    exact ⟨a,by cases s <;> cases up <;> simp [asInt] at * <;> omega⟩
  · rw [show signed t s x-1 = signed t s (x-1) by unfold signed; omega]
    obtain ⟨a,b⟩ := parts s (x-1) (by omega)
    rw [b]
    exact ⟨a,by cases s <;> cases up <;> simp [asInt] at * <;> omega⟩

theorem ordered_key (t : Format) (u v : Nat) :
    value t u < value t v ↔ key t u < key t v := by
  have a := rank_order t (mag t u) (mag t v)
  have b := rank_zero t (mag t u)
  have c := rank_zero t (mag t v)
  unfold value key
  cases signBit t u <;> cases signBit t v <;> simp [asInt] <;> omega

theorem nextafter_adjacent (t : Format) (s : Bool) {x : Nat} (finite : x ≤ t.inf)
    (up : Bool) (room : x = t.inf → up = s) (w : Nat) :
    let u := signed t s x
    let v := stepBits t s x up
    if up then value t u < value t v ∧ ¬(value t u < value t w ∧ value t w < value t v)
    else value t v < value t u ∧ ¬(value t v < value t w ∧ value t w < value t u) := by
  have h := (step_adjacent t s finite up room).2
  obtain ⟨a,b,_⟩ := signed_parts s (Nat.lt_of_le_of_lt finite (special_fit t).2.1)
  have k : key t (signed t s x) = asInt s x := by rw [key,a,b]
  simp only [ordered_key,k,h]
  cases up <;> simp <;> omega

-- The descending tentative bit is clear even when the preceding trial failed.
def rootBits (a : Nat) : Nat → Nat → Nat
  | 0,r => r
  | i+1,r =>
    let v := r ||| 2^i
    rootBits a i (if square v ≤ a then v else r)

theorem root_bits (a i r : Nat) (multiple : 2^i ∣ r) :
    rootBits a i r = rootLoop a i r := by
  induction i generalizing r with
  | zero => rfl
  | succ i ih =>
    simp only [rootBits,rootLoop,root_bit _ _ multiple]
    have d : 2^i ∣ r := Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ _)) multiple
    apply ih
    split
    · exact Nat.dvd_add d (Nat.dvd_refl _)
    · exact d

-- Model the wrapping unsigned register after every left shift and increment.
def reduce32 (b : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0,a,q => (a,q)
  | k+1,a,q =>
    let d := b*2^k
    if a ≥ d then reduce32 b k (a-d) ((2*q+1)%2^32) else reduce32 b k a ((2*q)%2^32)

theorem reduce_register (b k a q : Nat) :
    reduce32 b k a (q%2^32) =
      let (r,w) := reduceLoop b k a q
      (r,w%2^32) := by
  induction k generalizing a q with
  | zero => rfl
  | succ k ih =>
    simp only [reduce32,reduceLoop]
    split
    · rw [show (2*(q%2^32)+1)%2^32 = (2*q+1)%2^32 by omega]
      exact ih _ _
    · rw [show 2*(q%2^32)%2^32 = 2*q%2^32 by omega]
      exact ih _ _

def adjust (a b maxFinite q : Nat) (near : Bool) :=
  if near && a != 0 && (a > maxFinite/2 || a+a > b || (a+a == b && q%2 == 1))
    then (q+1)%2^32 else q

theorem remquo_register (t : Format) {x y : Nat} (px : 0 < x) (py : 0 < y)
    (fx : x < t.inf) (fy : y < t.inf) (near : Bool) :
    let a := rank t x
    let b := rank t y
    let (r,q) := reduce32 b (ilogb t x-ilogb t y+1).toNat a 0
    r = a%b ∧ adjust r b (rank t (t.inf-1)) q near = quotient a b near%2^32 := by
  have pos : 0 < rank t y := by have := rank_zero t y; omega
  have le : rank t y ≤ rank t (t.inf-1) := by have := rank_order t y (t.inf-1); omega
  have reg := reduce_register (rank t y) (ilogb t x-ilogb t y+1).toNat (rank t x) 0
  rw [reduction_count t px py fx fy] at reg
  have h : rank t x < rank t y*2^((rank t x).log2+1) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.le_mul_of_pos_left _ pos)
  simp only [Nat.zero_mod] at reg
  simp only [reg,adjust,quotient,reduce_exact h,Bool.and_eq_true,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq,decide_eq_true_eq,true_and]
  generalize rank t x % rank t y = rem
  generalize rank t x / rank t y = whole
  rw [Nat.mod_add_mod,Nat.mod_mod_of_dvd _ (show 2 ∣ 2^32 by decide)]
  cases near <;> simp only [Bool.false_eq_true,true_and,false_and,↓reduceIte]
  split <;> split <;> first | rfl | omega

def stepFlags (t : Format) (u : Nat) :=
  let c := classCode t u
  if c = 1 then OVERFLOW + INEXACT else if c = 3 ∨ c = 4 then UNDERFLOW + INEXACT else 0

theorem step_flags (t : Format) (u : Nat) (h : mag t u ≤ t.inf) :
    stepFlags t u = if mag t u = t.inf then OVERFLOW + INEXACT
      else if mag t u < t.unit then UNDERFLOW + INEXACT else 0 := by
  have p := (format_bounds t).1
  simp only [stepFlags,classCode,clear_sign,Nat.shiftRight_eq_div_pow,show 2^t.f = t.unit by rfl,
    if_neg (Nat.not_lt.mpr h)]
  have small : mag t u / t.unit = 0 ↔ mag t u < t.unit := Nat.div_eq_zero_iff_lt p
  repeat' first | rfl | omega | split

def nextAfter (t : Format) (r : RoundMode) (u v : Nat) : IEEE.Result :=
  let x := mag t u
  let y := mag t v
  let s := signBit t u
  let z := signBit t v
  if x > t.inf ∨ y > t.inf then ieeeAdd t r u v
  else if cmpEq s z x y then ⟨v,0⟩ else
    let a := stepBits t s x (cmpLt s z x y)
    ⟨a,stepFlags t a⟩

theorem nextafter_correct (t : Format) (r : RoundMode) (u v : Nat) :
    let out := nextAfter t r u v
    if mag t u > t.inf ∨ mag t v > t.inf then out = propagate t (mag t u) (mag t v)
    else if value t u = value t v then out = IEEE.Result.mk v 0
    else
      mag t out.bits ≤ t.inf ∧
      key t out.bits = key t u + (if value t u < value t v then 1 else -1) ∧
      out.flags = (if mag t out.bits = t.inf then OVERFLOW + INEXACT
        else if mag t out.bits < t.unit then UNDERFLOW + INEXACT else 0) := by
  dsimp only
  split
  · rename_i nan; simp only [nextAfter,if_pos nan,ieeeAdd,addSigns]
  rename_i good
  have cmp := cmp_values t (signBit t u) (signBit t v) (mag t u) (mag t v)
  have eq : cmpEq (signBit t u) (signBit t v) (mag t u) (mag t v) =
      decide (value t u = value t v) := cmp.1
  have lt : cmpLt (signBit t u) (signBit t v) (mag t u) (mag t v) =
      decide (value t u < value t v) := cmp.2
  simp only [nextAfter,if_neg good,eq,lt,decide_eq_true_eq]
  split
  · rfl
  rename_i ne
  have room : mag t u = t.inf → decide (value t u < value t v) = signBit t u := by
    intro h
    have neq : key t u ≠ key t v := by
      have := ordered_key t u v
      have := ordered_key t v u
      omega
    clear eq lt cmp ne
    simp only [ordered_key,key] at neq ⊢
    generalize signBit t u = s at *
    generalize signBit t v = z at *
    cases s <;> cases z <;> simp only [asInt,Bool.false_eq_true,↓reduceIte,
      decide_eq_false_iff_not,decide_eq_true_eq] at * <;> omega
  have a := step_adjacent t (signBit t u) (show mag t u ≤ t.inf by omega) _ room
  exact ⟨a.1,by simpa only [key,decide_eq_true_eq] using a.2,step_flags _ _ a.1⟩
end Dual.Math
