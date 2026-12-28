-- SPDX-License-Identifier: Apache-2.0
import RoundProof
import FloatPack

namespace Dual.Decimal
open IEEE Runtime

set_option exponentiation.threshold 4096

-- Equal trichotomies allow different units on the two sides.
def Same (a b c d : Nat) := (a < b ↔ c < d) ∧ (a = b ↔ c = d)

theorem Same.scale {a b c d u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    Same (a*u) (b*u) (c*v) (d*v) ↔ Same a b c d := by
  simp [Same,Nat.mul_lt_mul_right hu,Nat.mul_lt_mul_right hv,
    Nat.mul_right_cancel_iff hu,Nat.mul_right_cancel_iff hv]

def Cut (t : Format) (n d : Nat) (e : Int) (k : Int) (j : Nat) :=
  (2 * scaledNum n (e-k+t.f), j * scaledDen d (e-k+t.f))

def Equivalent (t : Format) (n d : Nat) (e : Int) (p q : Nat) (z : Int) :=
  ∀ k : Int, t.low ≤ k → k ≤ t.bias → ∀ j ≤ 4*t.unit,
    Same (Cut t n d e k j).1 (Cut t n d e k j).2 (Cut t p q z k j).1 (Cut t p q z k j).2

theorem bin_test (t : Format) {n d : Nat} (hn : 0 < n) (hd : 0 < d) (e k : Int)
    (lo : t.low ≤ k) :
    (Cut t n d e k (4*t.unit)).1 < (Cut t n d e k (4*t.unit)).2 ↔ bin t n d e ≤ k := by
  have eq : 4*t.unit = 2 * 2^(t.f+1) := by simp [Format.unit,Nat.pow_succ']; omega
  simp only [Cut,eq,Nat.mul_assoc,Nat.mul_lt_mul_left (by decide : 0 < 2)]
  rw [Nat.mul_comm (2^(t.f+1)),scale_lt,binade_spec hn hd,bin]
  omega

theorem parts_agree {a b c d m : Nat} (hb : 0 < b) (hd : 0 < d)
    (ha : a/b < m) (hc : c/d < m)
    (cuts : ∀ j ≤ 2*m, Same (2*a) (j*b) (2*c) (j*d)) :
    exactParts a b = exactParts c d := by
  have le (i : Nat) (hi : i ≤ m) : a/b < i ↔ c/d < i := by
    rw [Nat.div_lt_iff_lt_mul hb,Nat.div_lt_iff_lt_mul hd]
    simpa [Nat.mul_assoc,Nat.mul_lt_mul_left (by decide : 0 < 2)] using
      (cuts (2*i) (by omega)).1
  have eq : a/b = c/d := by have := le _ (Nat.le_of_lt ha); have := le _ (Nat.le_of_lt hc); omega
  have zero := (cuts (2*(a/b)) (by omega)).2
  have half := cuts (2*(a/b)+1) (by omega)
  have u := Nat.mod_add_div a b
  have v := Nat.mod_add_div c d
  rw [← eq,Nat.mul_comm d] at v
  rw [Nat.mul_comm b] at u
  simp only [Same,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at zero half
  simp only [exactParts,Parts.mk.injEq,decide_eq_decide]
  omega

theorem grid_agree (t : Format) (r : RoundMode) (s : Bool) (k : Int)
    {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (ha : a < b * 2^(t.f+1)) (hc : c < d * 2^(t.f+1))
    (cuts : ∀ j ≤ 4*t.unit, Same (2*a) (j*b) (2*c) (j*d)) (lo : t.low ≤ k) :
    roundGrid t r s k a b = roundGrid t r s k c d := by
  rw [← finish_spec t r s k lo a b hb ha,← finish_spec t r s k lo c d hd hc]
  have h := parts_agree (m := 2*t.unit) hb hd
    ((Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.mul_comm,Format.unit,← Nat.pow_succ']; exact ha))
    ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm,Format.unit,← Nat.pow_succ']; exact hc))
    (fun j h => cuts j (by omega))
  rw [h]

theorem equivalent_round {t n d e p q z} (hn : 0 < n) (hd : 0 < d) (hp : 0 < p) (hq : 0 < q)
    (h : Equivalent t n d e p q z) (r : RoundMode) (s : Bool) :
    ieeeRound t r s n d e = ieeeRound t r s p q z := by
  have kl : t.low ≤ bin t n d e := Int.le_max_left _ _
  have jl : t.low ≤ bin t p q z := Int.le_max_left _ _
  have cmp (k : Int) (l : t.low ≤ k) (u : k ≤ t.bias) :
      bin t n d e ≤ k ↔ bin t p q z ≤ k := by
    rw [← bin_test t hn hd e k l,← bin_test t hp hq z k l]
    exact (h k l u _ (Nat.le_refl _)).1
  rw [ieeeRound,ieeeRound,if_neg (Nat.ne_of_gt hn),if_neg (Nat.ne_of_gt hp)]
  dsimp only
  have ok := cmp t.bias (by cases t <;> decide) (by omega)
  by_cases hi : bin t n d e ≤ t.bias
  · have eq : bin t n d e = bin t p q z := by
      have := cmp _ kl hi
      have := cmp _ jl (ok.mp hi)
      omega
    rw [eq]
    apply grid_agree t r s _ (Nat.mul_pos hd (Nat.two_pow_pos _))
      (Nat.mul_pos hq (Nat.two_pow_pos _)) (scaled_bounds t hn hd e).1
      (scaled_bounds t hp hq z).1 _ jl
    unfold scale
    rw [eq]
    exact h _ jl (ok.mp hi)
  · simp only [roundGrid,show (t.bias : Int) < bin t n d e by omega,
      show (t.bias : Int) < bin t p q z by omega,true_or,if_true]

theorem decimal_bound : 5^1075 < (10:Nat)^752 ∧ 2^54*5^1075 < (10:Nat)^768 ∧
    2^54*2^1023 < (10:Nat)^768 := by decide

theorem long_midpoint : 10^767 ≤ (2^54-1)*5^1075 ∧ ((2^54-1)*5^1075 : Nat)%10 ≠ 0 := by
  decide

def coefficient (j : Nat) (w : Int) := j * 2^(-w).toNat * 5^w.toNat

theorem midpoint_digits (t : Format) (k : Int) (lo : t.low ≤ k) (hi : k ≤ t.bias)
    (j : Nat) (hj : j ≤ 4*t.unit) : coefficient j ((t.f : Int)+1-k) < 10^768 := by
  have bound := format_bounds t
  have f : t.f ≤ 52 := bound.2.1
  have a : t.bias ≤ 1023 := bound.2.2.2.2.1
  have b : t.unit ≤ 2^52 := bound.2.2.1
  have cap : j ≤ 2^54 := by omega
  unfold Format.low at lo
  unfold coefficient
  by_cases sign : 0 ≤ (t.f : Int)+1-k
  · rw [show (-((t.f : Int)+1-k)).toNat = 0 by omega,Nat.pow_zero,Nat.mul_one]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul cap
      (Nat.pow_le_pow_right (by decide) (by omega))) decimal_bound.2.1
  · rw [show ((t.f : Int)+1-k).toNat = 0 by omega,Nat.pow_zero,Nat.mul_one]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul cap
      (Nat.pow_le_pow_right (by decide) (by omega))) decimal_bound.2.2

theorem cut_decimal (t : Format) (n d : Nat) (k : Int) (j : Nat) :
    let w := (t.f : Int)+1-k
    Same (Cut t n d 0 k j).1 (Cut t n d 0 k j).2
      (n*10^w.toNat) (coefficient j w*d) := by
  let s := (0 : Int)-k+t.f
  let w := (t.f : Int)+1-k
  have eq : s.toNat+1+(-w).toNat = w.toNat+(-s).toNat := by unfold w s; omega
  have pos (a : Nat) : 0 < 5^a := Nat.pow_pos (by decide)
  apply (Same.scale (u := 2^(-w).toNat*5^w.toNat) (v := 2^(-s).toNat)
    (Nat.mul_pos (Nat.two_pow_pos _) (pos _)) (Nat.two_pow_pos _)).mp
  change Same (2*(n*2^s.toNat)*(2^(-w).toNat*5^w.toNat))
    (j*(d*2^(-s).toNat)*(2^(-w).toNat*5^w.toNat)) (n*10^w.toNat*2^(-s).toNat)
    (coefficient j w*d*2^(-s).toNat)
  have pow : 2^s.toNat * 2 * 2^(-w).toNat = 2^w.toNat * 2^(-s).toNat := by
    rw [← Nat.pow_succ,← Nat.pow_add,eq,Nat.pow_add]
  have l : 2*(n*2^s.toNat)*(2^(-w).toNat*5^w.toNat) = n*10^w.toNat*2^(-s).toNat := by
    rw [show (10:Nat) = 2*5 by decide,Nat.mul_pow]
    calc
      _ = n*(2^s.toNat * 2 * 2^(-w).toNat)*5^w.toNat := by ac_rfl
      _ = _ := by rw [pow]; ac_rfl
  have r : j*(d*2^(-s).toNat)*(2^(-w).toNat*5^w.toNat) =
      coefficient j w*d*2^(-s).toNat := by unfold coefficient; ac_rfl
  rw [l,r]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem sticky_order {p r v k u z c : Nat} (hp : 10^799 ≤ p) (hc : c < 10^768)
    (hr : 0 < r) (hl : r < 10^k) (hv : 0 < v) (hu : v < 10^k) :
    Same ((p*10^k+r)*10^u) (c*10^z) ((p*10^k+v)*10^u) (c*10^z) := by
  have pos : 0 < 10^u := Nat.pow_pos (by decide)
  by_cases e : k+u ≤ z
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le e
    rw [hi,Nat.pow_add (m := k+u),Nat.pow_add,Nat.mul_comm (10^k*10^u),
      ← Nat.mul_assoc,← Nat.mul_assoc]
    apply (Same.scale pos pos).mpr
    by_cases gt : p < c*10^i
    · have := Nat.mul_le_mul_right (10^k) gt
      rw [Nat.succ_mul] at this
      unfold Same; omega
    · have := Nat.mul_le_mul_right (10^k) (Nat.le_of_not_gt gt)
      unfold Same; omega
  · have cp : c < p := Nat.lt_of_lt_of_le hc
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hp)
    have less := Nat.mul_le_mul (Nat.le_of_lt cp) (Nat.pow_le_pow_right (n := 10) (by decide)
      (show z ≤ k+u by omega))
    rw [Nat.pow_add,← Nat.mul_assoc] at less
    have := Nat.mul_lt_mul_of_pos_right (show p*10^k < p*10^k+r by omega) pos
    have := Nat.mul_lt_mul_of_pos_right (show p*10^k < p*10^k+v by omega) pos
    unfold Same; omega

theorem sticky_cuts (t : Format) {p r v k : Nat} (hp : 10^799 ≤ p)
    (hr : 0 < r) (hl : r < 10^k) (hv : 0 < v) (hu : v < 10^k) (a b : Nat) :
    Equivalent t ((p*10^k+r)*10^a) (10^b) 0 ((p*10^k+v)*10^a) (10^b) 0 := by
  intro x lo hi j hj
  have l := cut_decimal t ((p*10^k+r)*10^a) (10^b) x j
  have g := cut_decimal t ((p*10^k+v)*10^a) (10^b) x j
  have m := sticky_order (u := a+((t.f : Int)+1-x).toNat) (z := b) hp
    (midpoint_digits t x lo hi j hj) hr hl hv hu
  rw [Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc] at m
  exact ⟨l.1.trans (m.1.trans g.1.symm),l.2.trans (m.2.trans g.2.symm)⟩

-- k+1 discarded digits leave either an exact prefix or a single appended 1.
def sentinel (r k : Nat) := if r = 0 then 0 else 10^k

theorem sticky_800_exact (t : Format) (mode : RoundMode) (sign : Bool)
    {p r k : Nat} (hp : 10^799 ≤ p) (hr : r < 10^(k+1)) (a b : Nat) :
    ieeeRound t mode sign ((p*10^(k+1)+r)*10^a) (10^b) 0 =
    ieeeRound t mode sign ((p*10^(k+1)+sentinel r k)*10^a) (10^b) 0 := by
  by_cases eq : r = 0
  · simp [sentinel,eq]
  have hv : 0 < sentinel r k := by rw [sentinel,if_neg eq]; exact Nat.pow_pos (by decide)
  have hu : sentinel r k < 10^(k+1) := by rw [sentinel,if_neg eq,Nat.pow_succ]; omega
  have pos (i : Nat) : 0 < 10^i := Nat.pow_pos (by decide)
  apply equivalent_round _ (pos b) _ (pos b) (sticky_cuts t hp (by omega) hr hv hu a b)
  all_goals exact Nat.mul_pos (by omega) (pos a)

theorem rational_round (t : Format) (r : RoundMode) (s : Bool) (n d : Nat) (e : Int)
    (hd : 0 < d) :
    ieeeRound t r s n d e = ieeeRound t r s (scaledNum n e) (scaledDen d e) 0 := by
  by_cases hz : n = 0
  · simp [hz,ieeeRound,scaledNum]
  apply equivalent_round (by omega) hd (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
    (Nat.mul_pos hd (Nat.two_pow_pos _)) _ r s
  intro k _ _ j _
  let u := e-k+t.f
  let v := (0 : Int)-k+t.f
  apply (Same.scale (Nat.two_pow_pos (e.toNat+v.toNat)) (Nat.two_pow_pos u.toNat)).mp
  have eq : (-u).toNat + (e.toNat+v.toNat) = (-e).toNat + ((-v).toNat+u.toNat) := by
    unfold u v; omega
  have eq' : u.toNat+(e.toNat+v.toNat) = e.toNat+(v.toNat+u.toNat) := by omega
  simp only [Cut,scaledNum,scaledDen,Nat.mul_assoc,← Nat.pow_add]
  unfold u v at *
  rw [eq,eq']
  simp only [Nat.add_assoc]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem decimal_exact (t : Format) (r : RoundMode) (s : Bool) (n : Nat) (e : Int) :
    ieeeRound t r s (n*5^e.toNat) (5^(-e).toNat) e =
    ieeeRound t r s (n*10^e.toNat) (10^(-e).toNat) 0 := by
  rw [rational_round _ _ _ _ _ e (Nat.pow_pos (by decide))]
  simp only [scaledNum,scaledDen,Nat.mul_assoc,← Nat.mul_pow]

theorem hex_exact (t : Format) (r : RoundMode) (s : Bool) (h : Big) (e : Int) (ok : BigInv h) :
    pack t r s h (init 1) e = ieeeRound t r s (scaledNum h.val e) (scaledDen 1 e) 0 :=
  (pack_one t r s e ok).trans (rational_round t r s _ _ _ (by decide))

theorem decimal_pack (t : Format) (r : RoundMode) (s : Bool) (n : Nat) (e : Int)
    {p q : Big} (hp : BigInv p) (hq : BigInv q)
    (pn : p.val = n*5^e.toNat) (qn : q.val = 5^(-e).toNat)
    (fit : 0 < p.val → q.val ≠ 1 → Fits p q (scale t p.val q.val e)) :
    pack t r s p q e = ieeeRound t r s (n*10^e.toNat) (10^(-e).toNat) 0 := by
  rw [pack_correct t r s e hp hq (by rw [qn]; exact Nat.pow_pos (by decide)) fit,
    pn,qn,decimal_exact]

abbrev radix : Nat := 1000000000

def digits : List Nat → Nat
  | [] => 0
  | x::xs => x + radix*digits xs

def mulDigits (f : Nat) : List Nat → Nat → List Nat
  | [],c => if c = 0 then [] else [c]
  | x::xs,c => (x*f+c)%radix :: mulDigits f xs ((x*f+c)/radix)

theorem carry_exact (f : Nat) (xs : List Nat) (c : Nat) :
    digits (mulDigits f xs c) = digits xs*f+c := by
  induction xs generalizing c with
  | nil => by_cases h : c = 0 <;> simp [digits,mulDigits,h]
  | cons x xs ih =>
    simp only [digits,mulDigits,ih,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    have := Nat.mod_add_div (x*f+c) radix
    omega

def expand (f : Nat) : Nat → List Nat → List Nat
  | 0,xs => xs
  | k+1,xs => mulDigits f (expand f k xs) 0

theorem expand_exact (f k : Nat) (xs : List Nat) :
    digits (expand f k xs) = digits xs*f^k := by
  induction k with
  | zero => simp [expand]
  | succ k ih => rw [expand,carry_exact,ih,Nat.pow_succ,Nat.mul_assoc,Nat.add_zero]

theorem split_limbs (m : Nat) :
    digits [m%radix,m/radix%radix,m/radix/radix] = m := by
  simp only [digits,radix] at *
  omega

theorem decimal_increment (r : RoundMode) (s : Bool) (p g tail b : Nat)
    (hb : 0 < b) (hg : g < 10) (ht : tail < b) :
    nearest r s (p*(10*b)+g*b+tail) (10*b) =
      p + (bump r s ⟨p,decide (g ≠ 0 ∨ tail ≠ 0),decide (g > 5 ∨ g = 5 ∧ tail ≠ 0),
        decide (g = 5 ∧ tail = 0)⟩).toNat := by
  have lt : g*b+tail < 10*b := by
    have := Nat.mul_le_mul_right b (show g ≤ 9 by omega)
    omega
  have lo : g < 5 → g*b ≤ 4*b := fun h => Nat.mul_le_mul_right _ (by omega)
  have hi : 5 < g → 6*b ≤ g*b := fun h => Nat.mul_le_mul_right _ (by omega)
  have zero : g*b = 0 ↔ g = 0 := by simp [Nat.mul_eq_zero,Nat.ne_of_gt hb]
  have mid : g = 5 → g*b = 5*b := by intro e; rw [e]
  have pos : 0 < 10*b := by omega
  rw [nearest,← bump_spec _ _ _ _ pos,Nat.add_assoc,Nat.mul_comm p,
    Nat.mul_add_div pos,Nat.div_eq_of_lt lt,Nat.add_zero]
  have eq : exactParts (10*b*p+(g*b+tail)) (10*b) =
      ⟨p,decide (g ≠ 0 ∨ tail ≠ 0),decide (g > 5 ∨ g = 5 ∧ tail ≠ 0),
        decide (g = 5 ∧ tail = 0)⟩ := by
    simp only [exactParts,Nat.mul_add_div pos,Nat.div_eq_of_lt lt,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt lt,Parts.mk.injEq,decide_eq_decide]
    simp only [true_and]
    omega
  rw [eq]


def convert (t : Format) (mode : RoundMode) (s : Bool) (d : Nat) (e : Int) :=
  ieeeRound t mode s (d*5^e.toNat) (5^(-e).toNat) e

theorem ratio_cancel (t : Format) (r : RoundMode) (s : Bool) (a b c d : Nat)
    (p : 0 < b) (q : 0 < d) (eq : a*d = c*b) :
    ieeeRound t r s a b 0 = ieeeRound t r s c d 0 := by
  by_cases z : a = 0
  · have : c = 0 := Nat.mul_right_cancel p (by rw [← eq,z,Nat.zero_mul,Nat.zero_mul])
    simp [ieeeRound,z,this]
  have nz : 0 < c := by
    have h := Nat.mul_pos (show 0 < a by omega) q
    rw [eq] at h
    exact Nat.pos_of_mul_pos_right h
  apply equivalent_round (by omega) p nz q _ r s
  intro k _ _ j _
  apply (Same.scale q p).mp
  simp only [Cut,scaledNum,scaledDen]
  have l (i : Nat) : 2*(a*i)*d = 2*(c*i)*b := by
    rw [Nat.mul_assoc,Nat.mul_right_comm a,eq,Nat.mul_right_comm c,← Nat.mul_assoc]
  have g (i : Nat) : j*(b*i)*d = j*(d*i)*b := by ac_rfl
  rw [l,g]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem move_exponent (t : Format) (r : RoundMode) (s : Bool) (m k : Nat) (e : Int) :
    convert t r s (m*10^k) e = convert t r s m (e+k) := by
  simp only [convert,decimal_exact]
  apply ratio_cancel _ _ _ _ _ _ _ (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  simp only [Nat.mul_assoc,← Nat.pow_add]
  rw [show k+e.toNat+(-(e+k)).toNat = (e+k).toNat+(-e).toNat by omega]

theorem sticky_conversion (t : Format) (r : RoundMode) (s : Bool) {p v k : Nat}
    (hp : 10^799 ≤ p) (hv : v < 10^(k+1)) (e : Int) :
    convert t r s (p*10^(k+1)+v) e =
      if v = 0 then convert t r s p (e+(k+1:Nat))
      else convert t r s (p*10+1) (e+k) := by
  by_cases z : v = 0
  · rw [if_pos z,z,Nat.add_zero,move_exponent]
  rw [if_neg z,← move_exponent,convert,convert,decimal_exact,decimal_exact,
    sticky_800_exact t r s hp hv,sentinel,if_neg z,Nat.pow_succ',← Nat.mul_assoc,
    Nat.add_mul (p*10) 1,Nat.one_mul]

-- Translation rounds positive literals to nearest, before unary negation.
def literal (t : Format) (p q : Nat) (e : Int) :=
  let b := binade p q+e
  let k := max t.low b
  let a := scaledNum p (e-k+t.f)
  let d := scaledDen q (e-k+t.f)
  let m := a/d
  let up := 2*(a%d) > d ∨ (2*(a%d) = d ∧ m%2 = 1)
  if p = 0 then 0 else if b > t.bias then t.inf
  else if b < -(t.bias:Int)-t.f then 0
  else (k+t.bias-1).toNat*t.unit + (m+(if up then 1 else 0))

theorem literal_correct (t : Format) (p q : Nat) (e : Int) (hq : 0 < q) :
    literal t p q e = (ieeeRound t .nearestEven false p q e).bits := by
  by_cases z : p = 0
  · simp [literal,ieeeRound,z,signed]
  have nz : 0 < p := by omega
  let k := bin t p q e
  let a := scaledNum p (scale t p q e)
  let d := scaledDen q (scale t p q e)
  have hd : 0 < d := Nat.mul_pos hq (Nat.two_pow_pos _)
  have near : nearest .nearestEven false a d =
      a/d + (if 2*(a%d) > d ∨ 2*(a%d) = d ∧ a/d%2 = 1 then 1 else 0) := by
    have h := Nat.mod_add_div a d
    rw [Nat.mul_comm d] at h
    have := Nat.mod_lt a hd
    simp only [nearest,upper,Nat.succ_mul]
    generalize hq : decide ((a/d*d+d-a < a-a/d*d) ∨ (a-a/d*d = a/d*d+d-a ∧ a/d%2 = 1)) = flag
    cases flag <;> simp only [decide_eq_true_eq,decide_eq_false_iff_not,Bool.toNat_true,Bool.toNat_false] at hq ⊢ <;> split <;> omega
  have eq : (k+t.bias-1).toNat = (k-t.f-t.emin).toNat := by
    unfold Format.emin Format.low; omega
  rw [literal,ieeeRound,if_neg z,if_neg z]
  dsimp only
  change (if binade p q+e > t.bias then t.inf else if binade p q+e < -(t.bias:Int)-t.f then 0
    else (k+t.bias-1).toNat*t.unit + (a/d+(if 2*(a%d)>d ∨ 2*(a%d)=d ∧ a/d%2=1 then 1 else 0)))
    = (roundGrid t .nearestEven false k a d).bits
  rw [← near,eq]
  have hi : nearest .nearestEven false a d ≤ 2*t.unit := nearest_bound t .nearestEven false hd (scaled_bounds t nz hq e).1
  have hlow : t.low ≤ (t.bias:Int) := by cases t <;> decide
  have b : k = max t.low (binade p q+e) := rfl
  by_cases over : binade p q+e > t.bias
  · simp [over,roundGrid,show (t.bias:Int) < k by omega,overflow,signed]
  rw [if_neg over]
  by_cases tiny : binade p q+e < -(t.bias:Int)-t.f
  · have kg : k = t.low := by unfold Format.low at *; omega
    have lt : 2*a < d := by
      have h := (scale_lt p q (scale t p q e+1) 0).mpr ((binade_spec nz hq _).mpr
        (by unfold scale; change binade p q < _; rw [show bin t p q e = t.low from kg]; unfold Format.low; omega))
      let v := scale t p q e
      have g : p*2^(v.toNat+1) < q*2^(-v).toNat := by
        rw [Nat.pow_zero,Nat.mul_one] at h
        exact (cross _ _ _ _ _ _ (by unfold v; omega)).mp h
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 2] at g
      exact g
    rw [if_pos tiny,roundGrid,near,Nat.div_eq_of_lt (by omega : a < d),Nat.mod_eq_of_lt (by omega : a < d),
      if_neg (by omega : ¬(2*a > d ∨ 2*a = d ∧ 0%2 = 1))]
    have := (format_bounds t).1
    rw [if_neg (by omega)]
    simp [encodeFinite,signed,kg,Format.emin]
  rw [if_neg tiny]
  simp only [roundGrid,encodeFinite,signed,if_neg (by decide : ¬false = true),Nat.zero_add]
  split
  · have j : k = t.bias := by omega
    have carry : nearest .nearestEven false a d = 2*t.unit := by omega
    rw [j,carry]
    cases t <;> decide
  · rfl


theorem hex_order {p r v k z j : Nat} (large : 2^54 ≤ p) (small : j ≤ 2^54)
    (hr : 0 < r) (hl : r < 2^k) (hv : 0 < v) (hu : v < 2^k) :
    Same (p*2^k+r) (j*2^z) (p*2^k+v) (j*2^z) := by
  by_cases e : k ≤ z
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le e
    rw [hi,Nat.add_comm k i,Nat.pow_add,← Nat.mul_assoc]
    by_cases gt : p < j*2^i
    · have := Nat.mul_le_mul_right (2^k) gt
      rw [Nat.succ_mul] at this
      unfold Same; omega
    · have := Nat.mul_le_mul_right (2^k) (Nat.le_of_not_gt gt)
      unfold Same; omega
  · have := Nat.mul_le_mul (show j ≤ p by omega)
      (Nat.pow_le_pow_right (n := 2) (by decide) (show z ≤ k by omega))
    unfold Same; omega

theorem hex_sticky (t : Format) (mode : RoundMode) (s : Bool) {p r v k : Nat}
    (hp : 16^63 ≤ p) (hr : 0 < r) (hl : r < 2^k) (hv : 0 < v) (hu : v < 2^k) (e : Int) :
    ieeeRound t mode s (p*2^k+r) 1 e = ieeeRound t mode s (p*2^k+v) 1 e := by
  apply equivalent_round (by omega) (by decide) (by omega) (by decide) _ mode s
  intro x _ _ j hj
  let w := e-x+t.f
  have := (format_bounds t).2.2.1
  have big : 2^54 ≤ p := by omega
  have small : j ≤ 2^54 := by omega
  have l (n : Nat) : 2*(n*2^w.toNat) = n*2^(w.toNat+1) := by
    rw [Nat.pow_succ]; ac_rfl
  simp only [Cut,scaledNum,scaledDen,Nat.one_mul,l]
  rw [l,l]
  change Same ((p*2^k+r)*2^(w.toNat+1)) (j*2^(-w).toNat)
    ((p*2^k+v)*2^(w.toNat+1)) (j*2^(-w).toNat)
  by_cases h : w.toNat+1 ≤ (-w).toNat
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le h
    rw [hi,Nat.add_comm (w.toNat+1),Nat.pow_add (m := i),← Nat.mul_assoc,Same.scale
      (Nat.two_pow_pos _) (Nat.two_pow_pos _)]
    exact hex_order big small hr hl hv hu
  · have b := Nat.mul_le_mul small (Nat.pow_le_pow_right (n := 2) (by decide)
      (Nat.le_of_not_gt h))
    have le := Nat.le_mul_of_pos_right p (Nat.two_pow_pos k)
    have a := Nat.mul_lt_mul_of_pos_right (show 2^54 < p*2^k+r by omega) (Nat.two_pow_pos (w.toNat+1))
    have c := Nat.mul_lt_mul_of_pos_right (show 2^54 < p*2^k+v by omega) (Nat.two_pow_pos (w.toNat+1))
    unfold Same; omega

-- The stdlib uses 128 words. Bound both inputs after alignment, including
-- the doubled remainder used to decide halfway cases.
theorem decimal_capacity (t : Format) {n p q : Nat} {e : Int}
    (len : n ≤ 801) (hi : (n:Int)+e ≤ 310) (lo : -325 ≤ (n:Int)+e)
    (pn : 0 < p) (qn : 0 < q) (num : p < 10^n*5^e.toNat) (den : q = 5^(-e).toNat) :
    let v := scale t p q e
    scaledNum p v < 2^4096 ∧ 2*scaledDen q v < 2^4096 := by
  let v := scale t p q e
  have h := format_bounds t
  have bp : p < 10^801 := by
    apply Nat.lt_of_lt_of_le num
    have le := Nat.mul_le_mul_left (10^n) (Nat.pow_le_pow_left (show 5 ≤ 10 by decide) e.toNat)
    rw [← Nat.pow_add] at le
    exact Nat.le_trans le (Nat.pow_le_pow_right (by decide) (by omega))
  have dq : q ≤ 5^1126 := by rw [den]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have up := (scaled_bounds t pn qn e).1
  by_cases left : 0 ≤ v
  · have eq : scaledDen q v = q := by
      rw [scaledDen,show (-v).toNat = 0 by omega,Nat.pow_zero,Nat.mul_one]
    have b := Nat.mul_le_mul dq (Nat.pow_le_pow_right (n := 2) (by decide)
      (show t.f+1 ≤ 53 by omega))
    rw [show scale t p q e = v by rfl,eq] at up
    exact ⟨Nat.lt_of_lt_of_le up (Nat.le_trans b (by decide)),by rw [eq]; omega⟩
  have av : scaledNum p v = p := by
    rw [scaledNum,show v.toNat = 0 by omega,Nat.pow_zero,Nat.mul_one]
  refine ⟨by rw [av]; omega,?_⟩
  by_cases k : t.low < bin t p q e
  · have l := (scaled_bounds t pn qn e).2 k
    have le := Nat.le_mul_of_pos_right (scaledDen q v) h.1
    rw [av] at l
    have b : scaledDen q v < 10^801 := Nat.lt_of_le_of_lt (Nat.le_trans le l) bp
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left b (by decide : 0 < 2)) (by decide)
  · have vv : (-v).toNat ≤ 1126 := by unfold v scale; omega
    have u := Nat.mul_le_mul dq (Nat.pow_le_pow_right (n := 2) (by decide) vv)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 u) (by decide)

def decimalLimbs (m : Nat) (e : Int) :=
  expand (if e < 0 then 5 else 2) e.natAbs [m%radix,m/radix%radix,m/radix/radix]

theorem terminating_decimal (m : Nat) (e : Int) :
    digits (decimalLimbs m e) * 2^(-e).toNat = m * 2^e.toNat * 10^(-e).toNat := by
  rw [decimalLimbs,expand_exact,split_limbs]
  by_cases lt : e < 0
  · rw [if_pos lt,show e.toNat = 0 by omega,show e.natAbs = (-e).toNat by omega,
      Nat.pow_zero,Nat.mul_one,Nat.mul_assoc,← Nat.mul_pow]
  · rw [if_neg lt,show (-e).toNat = 0 by omega,show e.natAbs = e.toNat by omega]

theorem expansion_bounds (t : Format) {x : Nat} (fx : x < t.inf) :
    digits (decimalLimbs (coeff t x) (power t x)) < radix^86 ∧ 9*86 ≤ (820:Nat) := by
  have h := (finite_fields t fx).1
  have b := format_bounds t
  have small : coeff t x ≤ 2^53 := by unfold Representable at h; omega
  rw [decimalLimbs,expand_exact,split_limbs]
  refine ⟨?_,by decide⟩
  split
  · apply Nat.lt_of_le_of_lt (Nat.mul_le_mul small (Nat.pow_le_pow_right (by decide)
      (show (power t x).natAbs ≤ 1074 by unfold Representable at h; omega)))
    decide
  · apply Nat.lt_of_le_of_lt (Nat.mul_le_mul small (Nat.pow_le_pow_right (by decide)
      (show (power t x).natAbs ≤ 1023 by unfold Representable at h; omega)))
    decide

def nine : Nat → Nat → List Nat
  | 0,_ => []
  | j+1,v => v%10 :: nine j (v/10)

def decimalValue : List Nat → Nat
  | [] => 0
  | a::xs => a + 10*decimalValue xs

theorem nine_exact (k v : Nat) (small : v < 10^k) :
    (nine k v).length = k ∧ decimalValue (nine k v) = v ∧ ∀ d ∈ nine k v, d < 10 := by
  induction k generalizing v with
  | zero => simp [nine,decimalValue,show v = 0 by simpa using small]
  | succ k ih =>
    rw [Nat.pow_succ] at small
    obtain ⟨len,eq,lt⟩ := ih (v/10) ((Nat.div_lt_iff_lt_mul (by decide)).mpr small)
    simp [nine,decimalValue,len,eq,Nat.mod_add_div,lt,Nat.mod_lt _ (show 0 < 10 by decide)]
    exact lt

theorem join_decimal (xs ys : List Nat) :
    decimalValue (xs ++ ys) = decimalValue xs + 10^xs.length * decimalValue ys := by
  induction xs with
  | nil => simp [decimalValue]
  | cons x xs ih =>
    simp only [List.cons_append,List.length_cons,decimalValue,ih,Nat.pow_succ',Nat.mul_add,
      Nat.mul_assoc,Nat.add_assoc]

theorem render_exact (xs : List Nat) (valid : ∀ v ∈ xs, v < radix) :
    decimalValue (xs.flatMap (nine 9)) = digits xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨len,eq,_⟩ := nine_exact 9 x (valid x (by simp))
    rw [List.flatMap_cons,join_decimal,eq,len,ih (fun v h => valid v (by simp [h])),digits]

theorem bounded_carry (f c : Nat) (p : 0 < f) (l : f ≤ 5) (h : c < f)
    (xs : List Nat) (valid : ∀ v ∈ xs, v < radix) :
    ∀ v ∈ mulDigits f xs c, v < radix := by
  induction xs generalizing c with
  | nil =>
    rw [mulDigits]; split
    · simp
    · simp [show c < radix by unfold radix; omega]
  | cons x xs ih =>
    have lt := Nat.mul_le_mul_right f (valid x (List.mem_cons_self ..))
    rw [Nat.succ_mul,Nat.mul_comm radix f] at lt
    have carry := (Nat.div_lt_iff_lt_mul (show 0 < radix by decide)).mpr
      (show x*f+c < f*radix by omega)
    intro v hv
    rw [mulDigits] at hv
    rcases List.mem_cons.mp hv with rfl|m
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ carry (fun z hz => valid z (List.mem_cons_of_mem _ hz)) _ m

theorem decimal_digits (t : Format) {x : Nat} (fx : x < t.inf) :
    let m := coeff t x
    let e := power t x
    decimalValue ((decimalLimbs m e).flatMap (nine 9)) * 2^(-e).toNat =
      m * 2^e.toNat * 10^(-e).toNat := by
  have h := (finite_fields t fx).1
  have b := format_bounds t
  have small : coeff t x ≤ 2^53 := by unfold Representable at h; omega
  dsimp only
  rw [render_exact,terminating_decimal]
  unfold decimalLimbs
  generalize (power t x).natAbs = k
  induction k with
  | zero =>
    rw [expand]
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact Nat.mod_lt _ (by decide)
    · exact Nat.mod_lt _ (by decide)
    · unfold radix; omega
  | succ k ih =>
    rw [expand]
    apply bounded_carry _ _ _ _ _ _ ih <;> split <;> decide


-- The fast paths use 2^±1100 so directed rounding and flags still come from pack.
theorem huge (t : Format) (r : RoundMode) (s : Bool) {p q : Nat}
    (hq : 0 < q) (big : q*2^1024 ≤ p) :
    ieeeRound t r s p q 0 = ieeeRound t r s 1 1 1100 := by
  have pos : 0 < p := Nat.lt_of_lt_of_le (Nat.mul_pos hq (Nat.two_pow_pos _)) big
  have b : ¬binade p q < 1024 := by
    rw [← binade_spec pos hq]
    simpa [ratioLT,scaledNum,scaledDen] using Nat.not_lt.mpr big
  have bias := (format_bounds t).2.2.2.2.1
  have h : (t.bias:Int) < bin t p q 0 := by unfold bin; omega
  have g : (t.bias:Int) < bin t 1 1 1100 := by unfold bin; rw [binade_one (by decide)]; omega
  simp only [ieeeRound,if_neg (Nat.ne_of_gt pos),if_neg (by decide : (1:Nat) ≠ 0),
    roundGrid,h,g,true_or,if_true]

theorem tiny_cut (t : Format) {p q : Nat} (tiny : p*2^1075 < q)
    (k : Int) (lo : t.low ≤ k) {j : Nat} (nz : 0 < j) :
    (Cut t p q 0 k j).1 < (Cut t p q 0 k j).2 := by
  let u := (0:Int)-k+t.f
  have h := format_bounds t
  have le : u.toNat+1 ≤ 1075 := by unfold u; unfold Format.low at lo; omega
  have left := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide) le)) tiny
  rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 2] at left
  exact Nat.lt_of_lt_of_le left (Nat.le_trans (Nat.le_mul_of_pos_right q (Nat.two_pow_pos _))
    (Nat.le_mul_of_pos_left _ nz))

theorem tiny (t : Format) (r : RoundMode) (s : Bool) {p q : Nat}
    (hp : 0 < p) (small : p*2^1075 < q) :
    ieeeRound t r s p q 0 = ieeeRound t r s 1 1 (-1100) := by
  have hq : 0 < q := by omega
  have b : 1*2^1075 < 2^1100 := by decide
  rw [rational_round t r s 1 1 (-1100) (by decide)]
  apply equivalent_round hp hq (by decide) (by decide) _ r s
  intro k lo _ j _
  by_cases z : j = 0
  · simp [Nat.mul_eq_zero,Same,Cut,z,scaledNum,show p ≠ 0 by omega,Nat.ne_of_gt (Nat.two_pow_pos _)]
  have u := tiny_cut t small k lo (show 0 < j by omega)
  have v := tiny_cut t b k lo (show 0 < j by omega)
  change Same _ _ (Cut t 1 (2^1100) 0 k j).1 (Cut t 1 (2^1100) 0 k j).2
  unfold Same; omega

def parseDecimal (t : Format) (r : RoundMode) (s : Bool) (n m : Nat) (e : Int) :=
  if n = 0 then IEEE.Result.mk (signed t s 0) 0
  else if n+e > 310 then ieeeRound t r s 1 1 1100
  else if n+e < -325 then ieeeRound t r s 1 1 (-1100)
  else convert t r s m e

theorem parse_decimal (t : Format) (r : RoundMode) (s : Bool) {n m : Nat} (e : Int)
    (len : if n = 0 then m = 0 else 10^(n-1) ≤ m ∧ m < 10^n) :
    parseDecimal t r s n m e = ieeeRound t r s (m*10^e.toNat) (10^(-e).toNat) 0 := by
  by_cases z : n = 0
  · rw [if_pos z] at len
    simp [parseDecimal,z,len,ieeeRound]
  rw [if_neg z] at len
  rw [parseDecimal,if_neg z]
  have pos (k : Nat) : 0 < 10^k := Nat.pow_pos (by decide)
  split
  · apply Eq.symm
    apply huge _ _ _ (pos _)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 2^1024 ≤ 10^310))
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ len.1)
    rw [← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  split
  · have p := Nat.mul_pos (Nat.lt_of_lt_of_le (pos _) len.1) (pos e.toNat)
    apply Eq.symm
    apply tiny _ _ _ p
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right len.2 (pos _)) (Nat.two_pow_pos 1075))
    apply Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 2^1075 ≤ 10^324))
    simp only [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact decimal_exact ..

theorem parse_hex (t : Format) (r : RoundMode) (s : Bool) {n m : Nat} (e : Int)
    (len : 2^(4*n-4) ≤ m ∧ m < 2^(4*n)) :
    (if 4*(n:Int)+e > 1030 then ieeeRound t r s 1 1 1100
     else if 4*(n:Int)+e < -1076 then ieeeRound t r s 1 1 (-1100)
     else ieeeRound t r s m 1 e) = ieeeRound t r s m 1 e := by
  have eq := rational_round t r s m 1 e (by decide)
  simp only [scaledNum,scaledDen,Nat.one_mul] at eq
  split
  · rw [eq]; symm
    apply huge _ _ _ (Nat.two_pow_pos _)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ len.1)
    rw [← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  split
  · rw [eq]; symm
    apply tiny _ _ _ (Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) len.1) (Nat.two_pow_pos _))
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right len.2 (Nat.two_pow_pos _)) (Nat.two_pow_pos 1075))
    simp only [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rfl

end Dual.Decimal
