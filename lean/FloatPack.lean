-- SPDX-License-Identifier: Apache-2.0
import BigIntProof
import IEEE754

namespace Dual.Runtime
open IEEE

set_option exponentiation.threshold 4096

def gap (p q : Big) := (length p : Int) - length q

def gapCompare (p q : Big) : Int :=
  if 0 ≤ gap p q then compare p (shift q (gap p q).toNat)
  else compare (shift p (-(gap p q)).toNat) q

def leading (p q : Big) : Int :=
  gap p q - (if q.val = 1 then 0 else if gapCompare p q < 0 then 1 else 0)

theorem gap_test {p q : Big} (hp : BigInv p) (hq : BigInv q) :
    gapCompare p q < 0 ↔ ratioLT p.val q.val (gap p q) := by
  have lp := (length_le hp).mpr (capacity ▸ hp.bound)
  have lq := (length_le hq).mpr (capacity ▸ hq.bound)
  simp only [gapCompare,ratioLT,scaledNum,scaledDen,Int.neg_neg]
  split
  · have fit : q.val * 2^(gap p q).toNat < B^68 := by
      rw [capacity]
      apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (length_upper hq) (Nat.two_pow_pos _))
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold gap at *; omega)
    obtain ⟨e,h,_⟩ := shift_spec hq fit
    rw [(compare_spec hp h).1,e,show (-(gap p q)).toNat = 0 by omega,Nat.pow_zero,Nat.mul_one]
  · have fit : p.val * 2^(-(gap p q)).toNat < B^68 := by
      rw [capacity]
      apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (length_upper hp) (Nat.two_pow_pos _))
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold gap at *; omega)
    obtain ⟨e,h,_⟩ := shift_spec hp fit
    rw [(compare_spec h hq).1,e,show (gap p q).toNat = 0 by omega,Nat.pow_zero,Nat.mul_one]

theorem binade_limits {p q : Big} (hp : BigInv p) (hq : BigInv q)
    (pn : 0 < p.val) (qn : 0 < q.val) :
    gap p q - 1 ≤ binade p.val q.val ∧ binade p.val q.val ≤ gap p q := by
  have lp : 0 < length p := by have := (length_spec hp).1; omega
  have lq : 0 < length q := by have := (length_spec hq).1; omega
  have lt : p.val * 2^(length q-1) < q.val * 2^length p := by
    rw [Nat.mul_comm q.val]
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (length_upper hp) (Nat.two_pow_pos _))
      (Nat.mul_le_mul_left _ ((length_spec hq).2 qn).1)
  have ge : q.val * 2^(length p-1) < p.val * 2^length q := by
    rw [Nat.mul_comm p.val]
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (length_upper hq) (Nat.two_pow_pos _))
      (Nat.mul_le_mul_left _ ((length_spec hp).2 pn).1)
  have hi : ratioLT p.val q.val (gap p q+1) := by
    simp only [ratioLT,scaledNum,scaledDen,Int.neg_neg]
    exact (cross _ _ _ _ _ _ (by unfold gap; omega)).mpr lt
  have lo : ¬ ratioLT p.val q.val (gap p q-1) := by
    simp only [ratioLT,scaledNum,scaledDen,Int.neg_neg]
    exact mt (cross _ _ _ _ _ _ (by unfold gap; omega)).mp (Nat.not_lt_of_ge (Nat.le_of_lt ge))
  rw [binade_spec pn qn] at hi lo
  omega

theorem binade_one {n : Nat} (pn : 0 < n) : binade n 1 = (n.log2 : Int) := by
  have h : ¬ratioLT n 1 n.log2 := by
    simp [ratioLT,scaledNum,scaledDen,Nat.log2_self_le (Nat.ne_of_gt pn)]
  have u : ratioLT n 1 ((n.log2 : Int)+1) := by
    simpa [ratioLT,scaledNum,scaledDen,Int.toNat_add,show (-((n.log2 : Int)+1)).toNat = 0 by omega] using (Nat.lt_log2_self (n := n))
  rw [binade_spec pn (by decide)] at h u
  omega

theorem leading_spec {p q : Big} (hp : BigInv p) (hq : BigInv q)
    (pn : 0 < p.val) (qn : 0 < q.val) :
    leading p q = binade p.val q.val := by
  unfold leading
  split
  · rename_i one
    rw [gap,length_eq hp,length_eq hq,one,binade_one pn,bitCount,if_neg (by omega)]
    rw [show bitCount 1 = 1 by simp [bitCount]; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((Nat.log2_lt (by decide)).mpr (by decide)))]; omega
  · have := binade_limits hp hq pn qn
    simp only [gap_test hp hq,binade_spec pn qn]
    split <;> omega

structure Parts where
  m : Nat
  lost : Bool
  above : Bool
  tie : Bool

def exactParts (a b : Nat) : Parts :=
  ⟨a/b,decide (a%b ≠ 0),decide (b < 2*(a%b)),decide (b = 2*(a%b))⟩

def dyadic (p : Big) (s : Int) : Parts :=
  if 0 ≤ s then
    ⟨((window p 0).toNat * 2^(s.toNat%64)) % 2^64,false,false,false⟩
  else
    let cut := (-s-1).toNat
    let v := (window p cut).toNat
    let st := sticky p cut
    let guardBit := decide (v%2 = 1)
    ⟨v/2,st || guardBit,guardBit && st,guardBit && !st⟩

theorem sticky_true (p : Big) (c : Nat) : sticky p c = true ↔ p.val % 2^c ≠ 0 := by
  simp [Ne,← sticky_spec]

theorem cut_parts (p : Big) (c : Nat) (lt : p.val / (2^c*2) < 2^53) :
    let v := (window p c).toNat
    let st := sticky p c
    let bit := decide (v%2 = 1)
    Parts.mk (v/2) (st || bit) (bit && st) (bit && !st) = exactParts p.val (2^c*2) := by
  rw [← Nat.div_div_eq_div_mul] at lt
  have fit : p.val / 2^c < 2^64 := by omega
  simp only [window_spec,Nat.mod_eq_of_lt fit,exactParts,Nat.mod_mul,← Nat.div_div_eq_div_mul,
    Parts.mk.injEq,true_and]
  have bound := Nat.mod_lt p.val (Nat.two_pow_pos c)
  have h := sticky_spec p c
  have k := Nat.two_pow_pos c
  rcases show (p.val/2^c)%2 = 0 ∨ (p.val/2^c)%2 = 1 by omega with eq|eq <;>
    cases e : sticky p c <;> simp only [e,eq,Nat.mul_zero,Nat.mul_one,Bool.false_eq_true] at * <;>
    simp at h ⊢ <;> omega

theorem dyadic_spec {p : Big} (pos : 0 < p.val) (s : Int)
    (lt : scaledNum p.val s / scaledDen 1 s < 2^53) :
    dyadic p s = exactParts (scaledNum p.val s) (scaledDen 1 s) := by
  rw [dyadic]
  split
  · simp only [scaledNum,scaledDen,show (-s).toNat = 0 by omega,Nat.pow_zero,
      Nat.mul_one,Nat.div_one] at lt ⊢
    have sm := Nat.le_mul_of_pos_right p.val (Nat.two_pow_pos s.toNat)
    have le := Nat.le_mul_of_pos_left (2^s.toNat) pos
    have l : s.toNat < 53 := Nat.lt_of_not_le fun h =>
      Nat.not_le_of_lt lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) h) le)
    simp [window_spec,Nat.mod_eq_of_lt (show s.toNat < 64 by omega),
      Nat.mod_eq_of_lt (show p.val < 2^64 by omega),
      Nat.mod_eq_of_lt (show p.val*2^s.toNat < 2^64 by omega),exactParts,Nat.mod_one]
  · simp only [scaledNum,scaledDen,show s.toNat = 0 by omega,Nat.pow_zero,Nat.mul_one,
      Nat.one_mul,show (-s).toNat = (-s-1).toNat+1 by omega,Nat.pow_succ] at lt ⊢
    exact cut_parts p _ lt

def quotient (p q : Big) : Parts :=
  let (m,r) := divide p q
  let half := compare (shift r 1) q
  ⟨m.toNat,decide (r.n ≠ 0),decide (0 < half),decide (half = 0)⟩

theorem quotient_spec {p q : Big} (hp : BigInv p) (hq : BigInv q) (pos : 0 < q.val)
    (lt : p.val < q.val*2^53) (bound : q.val*2 ≤ B^68) :
    quotient p q = exactParts p.val q.val := by
  have pl : length p ≤ length q + 53 := by
    apply (length_le hp).mpr
    rw [Nat.pow_add]
    exact Nat.lt_trans lt (Nat.mul_lt_mul_of_pos_right (length_upper hq) (Nat.two_pow_pos _))
  obtain ⟨e,small,hr⟩ := divide_spec hp hq pos (by omega)
  obtain ⟨eq,inv,_⟩ := shift_spec hr (count := 1) (by rw [Nat.pow_one]; omega)
  obtain ⟨_,tie,above⟩ := compare_spec inv hq
  rw [Nat.pow_one,Nat.mul_comm] at eq
  rw [eq] at tie above
  rw [Nat.add_comm] at e
  have m : p.val / q.val = (divide p q).1.toNat := by
    conv => lhs; rw [e,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt small,Nat.zero_add]
  have r : p.val % q.val = (divide p q).2.val := by
    conv => lhs; rw [e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]
  simp only [quotient,exactParts,m,r,Ne,hr.zero,tie,above,eq_comm (a := q.val)]

def general (p q : Big) (s : Int) : Parts :=
  if s > 0 then quotient (shift p s.toNat) q else quotient p (shift q (-s).toNat)

def Fits (p q : Big) (s : Int) :=
  scaledNum p.val s < B^68 ∧ scaledDen q.val s * 2 ≤ B^68

theorem general_spec {p q : Big} (hp : BigInv p) (hq : BigInv q) (pos : 0 < q.val)
    {s : Int} (fit : Fits p q s)
    (lt : scaledNum p.val s < scaledDen q.val s * 2^53) :
    general p q s = exactParts (scaledNum p.val s) (scaledDen q.val s) := by
  unfold Fits scaledNum scaledDen at fit
  unfold general scaledNum scaledDen at *
  split
  · simp only [show (-s).toNat = 0 by omega,Nat.pow_zero,Nat.mul_one] at fit lt ⊢
    obtain ⟨e,h,_⟩ := shift_spec hp fit.1
    rw [← e] at lt ⊢
    exact quotient_spec h hq pos lt fit.2
  · simp only [show s.toNat = 0 by omega,Nat.pow_zero,Nat.mul_one] at fit lt ⊢
    obtain ⟨e,h,_⟩ := shift_spec hq (count := (-s).toNat) (by omega)
    rw [← e] at fit lt ⊢
    exact quotient_spec hp h (by rw [e]; exact Nat.mul_pos pos (Nat.two_pow_pos _)) lt fit.2

def away (mode : RoundMode) (s : Bool) := decide (mode = if s then .down else .up)

def bump (mode : RoundMode) (s : Bool) (r : Parts) :=
  r.lost && (away mode s || (decide (mode = .nearestEven) &&
    (r.above || (r.tie && decide (r.m%2 = 1)))))

theorem bump_spec (mode : RoundMode) (s : Bool) (a b : Nat) (pos : 0 < b) :
    bump mode s (exactParts a b) = upper mode s a b := by
  have e := Nat.mod_add_div a b
  rw [Nat.mul_comm b] at e
  have := Nat.mod_lt a pos
  apply Bool.eq_iff_iff.mpr
  cases mode <;> cases s <;>
    simp [bump,away,exactParts,upper,Nat.succ_mul] <;> omega

theorem lost_spec (mode : RoundMode) (s : Bool) (a b : Nat) (pos : 0 < b) :
    nearest mode s a b * b = a ↔ a%b = 0 := by
  rw [nearest,← bump_spec mode s a b pos]
  have e := Nat.mod_add_div a b
  rw [Nat.mul_comm b] at e
  have := Nat.mod_lt a pos
  by_cases z : a%b = 0
  · simp [bump,exactParts,z]; omega
  · cases bump mode s (exactParts a b) <;> simp [Nat.succ_mul] <;> omega

def finish (t : Format) (mode : RoundMode) (s : Bool) (k : Int) (r : Parts) : Result :=
  let m := r.m + (bump mode s r).toNat
  let (u,j) := if m ≥ 2^(t.f+1) then (m/2,k+1) else (m,k)
  if j > t.bias then
    ⟨signed t s (t.inf - (if !away mode s && decide (mode ≠ .nearestEven) then 1 else 0)),20⟩
  else
    ⟨signed t s ((j + t.bias - 1).toNat * t.unit + u),
      if r.lost then (if u < t.unit then 24 else 16) else 0⟩

theorem overflow_spec (t : Format) (mode : RoundMode) (s : Bool) :
    Result.mk (signed t s (t.inf - (if !away mode s && decide (mode ≠ .nearestEven)
      then 1 else 0))) 20 = overflow t mode s := by
  cases mode <;> cases s <;> rfl

theorem finish_spec (t : Format) (mode : RoundMode) (s : Bool) (k : Int)
    (lo : t.low ≤ k) (a b : Nat) (pos : 0 < b) (lt : a < b * 2^(t.f+1)) :
    finish t mode s k (exactParts a b) = roundGrid t mode s k a b := by
  have upperBound : a/b < 2^(t.f+1) := (Nat.div_lt_iff_lt_mul pos).mpr
    (by rw [Nat.mul_comm]; exact lt)
  have unitEq : 2^(t.f+1) = 2 * t.unit := Nat.pow_succ'
  rw [unitEq] at upperBound
  have bound : nearest mode s a b ≤ 2*t.unit := by
    unfold nearest
    cases upper mode s a b <;> simp <;> omega
  have tie : (exactParts a b).lost = true ↔ ¬ nearest mode s a b * b = a := by
    simp [exactParts,lost_spec mode s a b pos]
  simp only [finish,bump_spec mode s a b pos,unitEq,show (exactParts a b).m = a/b by rfl,
    show a/b + (upper mode s a b).toNat = nearest mode s a b by rfl,overflow_spec,roundGrid,tie,encodeFinite,Format.emin,Format.low]
  unfold Format.low at lo
  generalize nearest mode s a b = m at *
  by_cases carry : m ≥ 2*t.unit
  · have eq : m = 2*t.unit := by omega
    rw [if_pos carry]
    dsimp only
    by_cases over : k+1 > (t.bias : Int)
    · rw [if_pos over,if_pos (by omega)]
    rw [if_neg over,if_neg (by omega : ¬ ((t.bias : Int) < k ∨ k = t.bias ∧ 2*t.unit ≤ m))]
    have add : (k+1+t.bias-1).toNat = (k-t.f-(1-(t.bias : Int)-t.f)).toNat+1 := by omega
    rw [add,Nat.succ_mul]
    congr 1
    · congr 1; omega
    · simp [show ¬m/2 < t.unit by omega,show ¬m < t.unit by omega,INEXACT]
  · rw [if_neg carry]
    dsimp only
    by_cases over : k > (t.bias : Int)
    · rw [if_pos over,if_pos (by omega)]
    rw [if_neg over,if_neg (by omega : ¬ ((t.bias : Int) < k ∨ k = t.bias ∧ 2*t.unit ≤ m)),
      show k + t.bias - 1 = k-t.f-(1-(t.bias : Int)-t.f) by omega]
    by_cases e : m*b = a <;> simp [e,UNDERFLOW,INEXACT]

def pack (t : Format) (mode : RoundMode) (s : Bool) (p q : Big) (e : Int) : Result :=
  if p.n = 0 then ⟨signed t s 0,0⟩
  else
    let k := max t.low (leading p q + e)
    let count := e - k + t.f
    finish t mode s k (if q.val = 1 then dyadic p count else general p q count)

theorem dyadic_test {q : Big} (hq : BigInv q) :
    q.val = 1 ↔ q.n = 1 ∧ (q.v.headD 0).toNat = 1 := by
  obtain ⟨xs⟩ := q
  cases xs with
  | nil => decide
  | cons x xs =>
    cases xs with
    | nil => simp [Big.val,value,Big.n]
    | cons y ys =>
      have h := hq.2 1 (by simp)
      simp only [Big.val,Big.n,List.length_cons,Nat.pow_one,B] at *
      omega

theorem pack_correct (t : Format) (mode : RoundMode) (s : Bool) {p q : Big} (e : Int)
    (hp : BigInv p) (hq : BigInv q) (qn : 0 < q.val)
    (fit : 0 < p.val → q.val ≠ 1 → Fits p q (scale t p.val q.val e)) :
    pack t mode s p q e = ieeeRound t mode s p.val q.val e := by
  simp only [pack,hp.zero,ieeeRound]
  split
  · rfl
  have pn : 0 < p.val := by omega
  rw [leading_spec hp hq pn qn]
  let shift := scale t p.val q.val e
  have lt := (scaled_bounds t pn qn e).1
  have lt' : scaledNum p.val shift < scaledDen q.val shift * 2^53 :=
    Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.succ_le_succ (format_bounds t).2.1)))
  have den : 0 < scaledDen q.val shift := Nat.mul_pos qn (Nat.two_pow_pos _)
  change finish t mode s (bin t p.val q.val e)
    (if q.val = 1 then dyadic p shift else general p q shift) = _
  refine Eq.trans ?_ (finish_spec t mode s (bin t p.val q.val e) (Int.le_max_left _ _) _ _ den lt)
  split
  · rename_i one
    have b := (Nat.div_lt_iff_lt_mul den).mpr (by rw [Nat.mul_comm]; exact lt' :
      scaledNum p.val shift < 2^53 * scaledDen q.val shift)
    rw [one] at b
    exact congrArg _ ((dyadic_spec pn shift b).trans (congrArg (fun d =>
      exactParts (scaledNum p.val shift) (scaledDen d shift)) one.symm))
  · rw [general_spec hp hq qn (fit pn ‹_›) lt']

theorem pack_one (t : Format) (mode : RoundMode) (s : Bool) {p : Big} (e : Int)
    (hp : BigInv p) :
    pack t mode s p (init 1) e = ieeeRound t mode s p.val 1 e := by
  have eq : (init 1).val = 1 := (init_spec 1).1
  rw [pack_correct t mode s e hp (init_spec 1).2.2 (by omega) (fun _ h => (h eq).elim),eq]

theorem dyadic_shift_bound (t : Format) {n : Nat} (nz : 0 < n) (e : Int) :
    scale t n 1 e ≤ t.f := by
  rw [scale,bin,binade_one nz]
  omega

theorem pack_int_bounds (t : Format) {p q : Big} (hp : BigInv p) (hq : BigInv q)
    (pn : 0 < p.val) (qn : 0 < q.val) {e : Int} (lo : -2148 ≤ e) (hi : e ≤ 2045) :
    let g := gap p q
    let k := bin t p.val q.val e
    let s := scale t p.val q.val e
    (-2176 : Int) ≤ g ∧ g ≤ 2176 ∧ -4325 ≤ k ∧ k ≤ 4221 ∧ -6369 ≤ s ∧ s ≤ 6422 := by
  have lp := (length_le hp).mpr (capacity ▸ hp.bound)
  have lq := (length_le hq).mpr (capacity ▸ hq.bound)
  have := binade_limits hp hq pn qn
  have := format_bounds t
  simp only [gap,scale,bin,Format.low] at *
  omega

end Dual.Runtime
