-- SPDX-License-Identifier: Apache-2.0
import Std

namespace Dual.Runtime

set_option exponentiation.threshold 4096

abbrev W := BitVec 32
abbrev U := BitVec 64
abbrev B : Nat := 4294967296
abbrev DC_LIMBS : Nat := 68

-- The list is the initialized prefix v[0..n). An absent limb is never read.
structure Big where
  v : List W

def Big.n (a : Big) := a.v.length

def value : List W → Nat
  | [] => 0
  | x::xs => x.toNat + B * value xs

def Big.val (a : Big) := value a.v

def Normal (xs : List W) := ∀ j < xs.length, B^j ≤ value xs
def BigInv (a : Big) := a.n ≤ DC_LIMBS ∧ Normal a.v

def low (x : Nat) : W := BitVec.ofNat 32 x

@[simp] theorem low_nat (x : Nat) : (low x).toNat = x % B := BitVec.toNat_ofNat _ _

theorem digit_lt (x : W) : x.toNat < B := x.isLt

theorem value_lt (xs : List W) : value xs < B^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [value,List.length_cons,Nat.pow_succ]
    simp only [B] at *
    omega

theorem normal_bound {xs : List W} (h : Normal xs) {k : Nat} :
    xs.length ≤ k ↔ value xs < B^k := by
  constructor
  · exact fun le => Nat.lt_of_lt_of_le (value_lt xs) (Nat.pow_le_pow_right (by decide) le)
  · exact fun lt => Nat.le_of_not_lt (fun e => Nat.not_le_of_lt lt (h _ e))

theorem BigInv.bound {a : Big} (h : BigInv a) : a.val < B^68 :=
  (normal_bound h.2).mp h.1

theorem BigInv.zero {a : Big} (h : BigInv a) : a.n = 0 ↔ a.val = 0 := by
  have k := normal_bound h.2 (k := 0)
  rw [Nat.pow_zero] at k
  unfold Big.n Big.val
  omega

theorem Normal.tail {x : W} {xs : List W} (h : Normal (x::xs)) : Normal xs := by
  intro j hj
  have k := h (j+1) (by simpa)
  rw [Nat.pow_succ,value] at k
  simp only [B] at *
  omega

theorem Normal.cons {x : W} {xs : List W} (h : Normal xs)
    (pos : 0 < value (x::xs)) : Normal (x::xs) := by
  rintro (_|j) hj
  · exact pos
  · rw [Nat.pow_succ,value]
    have := h j (by simpa using hj)
    simp only [B] at *
    omega

theorem top_nonzero {xs : List W} {x : W} (h : Normal (xs ++ [x])) : x.toNat ≠ 0 := by
  induction xs with
  | nil =>
    have := h 0 (by simp)
    simp [value] at this
    omega
  | cons y ys ih => exact ih h.tail

def trimWords : List W → List W
  | [] => []
  | x::xs =>
    let t := trimWords xs
    if t.isEmpty && x.toNat == 0 then [] else x::t

def trim (a : Big) := Big.mk (trimWords a.v)

theorem trim_words (xs : List W) :
    value (trimWords xs) = value xs ∧ Normal (trimWords xs) ∧
    (trimWords xs).length ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl,fun _ h => by exact Nat.not_lt_zero _ h |>.elim, Nat.le_refl _⟩
  | cons x xs ih =>
    obtain ⟨eq,h,le⟩ := ih
    rw [trimWords]
    split
    · rename_i e
      simp at e
      rw [e.1,value] at eq
      exact ⟨by simp [value,e.2,← eq],fun _ k => by simp at k,Nat.zero_le _⟩
    · rename_i e
      refine ⟨by rw [value,value,eq],h.cons ?_,by simpa using le⟩
      rw [value]
      cases k : trimWords xs with
      | nil => simp [k] at e; omega
      | cons y ys =>
        have p := h 0 (by simp [k])
        rw [k,Nat.pow_zero] at p
        unfold B
        omega

theorem trim_spec (a : Big) (h : a.n ≤ 68) :
    (trim a).val = a.val ∧ BigInv (trim a) ∧ (trim a).n ≤ a.n :=
  let ⟨e,n,l⟩ := trim_words a.v
  ⟨e,⟨Nat.le_trans l h,n⟩,l⟩

def init (x : U) := trim ⟨[low x.toNat,low (x.toNat / B)]⟩

theorem init_spec (x : U) : (init x).val = x.toNat ∧ (init x).n ≤ 2 ∧ BigInv (init x) := by
  obtain ⟨eq,inv,h⟩ := trim_spec ⟨[low x.toNat,low (x.toNat / B)]⟩ (by change 2 ≤ 68; decide)
  refine ⟨eq.trans ?_,h,inv⟩
  have lt : x.toNat < 18446744073709551616 := x.isLt
  simp [Big.val,value,low_nat,B]
  omega

def cmpWords : List W → List W → Int
  | x::xs,y::ys =>
    let c := cmpWords xs ys
    if c ≠ 0 then c else if x.toNat = y.toNat then 0 else if x.toNat > y.toNat then 1 else -1
  | _,_ => 0

def compare (a b : Big) : Int :=
  if a.n ≠ b.n then (a.n : Int) - b.n else cmpWords a.v b.v

def Orders (c : Int) (x y : Nat) :=
  (c < 0 ↔ x < y) ∧ (c = 0 ↔ x = y) ∧ (0 < c ↔ y < x)

theorem cmp_words {xs ys : List W} (h : xs.length = ys.length) :
    Orders (cmpWords xs ys) (value xs) (value ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Orders,cmpWords,value]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have := ih (ys := ys) (by simpa using h)
      have := digit_lt x
      have := digit_lt y
      simp only [cmpWords,Orders,value,B] at *
      repeat' split <;> omega

theorem compare_spec {a b : Big} (ha : BigInv a) (hb : BigInv b) :
    Orders (compare a b) a.val b.val := by
  have less (x y : Big) (hy : BigInv y) (lt : x.n < y.n) : x.val < y.val :=
    Nat.lt_of_lt_of_le (value_lt x.v) (hy.2 x.n lt)
  rw [compare]
  split
  · unfold Orders
    have := less a b hb
    have := less b a ha
    omega
  · exact cmp_words (by change a.n = b.n; omega)

def bitCount (x : Nat) := if x = 0 then 0 else x.log2+1

theorem bitCount_bounds {x : Nat} (h : x ≠ 0) :
    0 < bitCount x ∧ 2^(bitCount x-1) ≤ x ∧ x < 2^bitCount x := by
  rw [bitCount,if_neg h]
  exact ⟨Nat.succ_pos _, Nat.log2_self_le h,Nat.lt_log2_self⟩

def length (a : Big) := match a.v.getLast? with
  | none => 0
  | some w => 32*(a.n-1) + bitCount w.toNat

theorem value_append (xs ys : List W) :
    value (xs ++ ys) = value xs + B^xs.length * value ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    rw [List.cons_append,value,ih,value,List.length_cons,Nat.pow_succ',Nat.mul_add,
      Nat.mul_assoc,Nat.add_assoc]

theorem length_spec {a : Big} (h : BigInv a) :
    (length a = 0 ↔ a.val = 0) ∧
    (0 < a.val → 2^(length a-1) ≤ a.val ∧ a.val < 2^length a) := by
  obtain ⟨xs⟩ := a
  rcases List.eq_nil_or_concat xs with rfl|⟨xs,w,rfl⟩
  · exact ⟨by decide,by decide⟩
  · rw [List.concat_eq_append] at h ⊢
    obtain ⟨p,l,u⟩ := bitCount_bounds (top_nonzero h.2)
    have eq : length ⟨xs ++ [w]⟩ = 32*xs.length + bitCount w.toNat := by
      simp [length,Big.n]
    have z := h.zero
    simp [Big.n] at z
    rw [eq]
    refine ⟨by omega,fun _ => ?_⟩
    rw [Big.val,value_append,show value [w] = w.toNat by simp [value],
      show 32*xs.length + bitCount w.toNat -1 = 32*xs.length + (bitCount w.toNat - 1) by omega,
      Nat.pow_add,Nat.pow_add 2 (32*xs.length),Nat.pow_mul]
    change B^xs.length * _ ≤ _ ∧ _ < B^xs.length * _
    have l' := Nat.mul_le_mul_left (B^xs.length) l
    have u' := Nat.mul_le_mul_left (B^xs.length) (Nat.succ_le_of_lt u)
    rw [Nat.mul_succ] at u'
    have := value_lt xs
    omega

def zeros (n : Nat) : List W := List.replicate n 0
def pad (xs : List W) (n : Nat) := xs ++ zeros (n-xs.length)

@[simp] theorem zeros_length (n : Nat) : (zeros n).length = n := by simp [zeros]

@[simp] theorem value_zeros (n : Nat) : value (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [show zeros (n+1) = 0 :: zeros n by rfl,value,ih]

@[simp] theorem pad_val (xs : List W) (n : Nat) : value (pad xs n) = value xs := by
  simp [pad,value_append]

theorem pad_len {xs : List W} {n : Nat} (h : xs.length ≤ n) : (pad xs n).length = n := by
  simp only [pad,List.length_append,zeros_length]; omega

-- A row accumulates a digit times y into x, least significant limb first.
def row (d : Nat) : List W → List W → Nat → List W × Nat
  | x::xs,y::ys,c =>
    let z := d*y.toNat+x.toNat+c
    let r := row d xs ys (z/B)
    (low z :: r.1, r.2)
  | _,_,c => ([],c)

theorem word_safe {d c : Nat} (hd : d < B) (hc : c < B) (x y : W) :
    d*y.toNat+x.toNat+c < 2^64 ∧ (d*y.toNat+x.toNat+c)/B < B := by
  have p := Nat.mul_le_mul (show d ≤ 4294967295 by exact Nat.le_of_lt_succ hd)
    (show y.toNat ≤ 4294967295 by omega)
  simp only [B] at *
  omega

theorem row_spec (xs ys : List W) {d c : Nat} (len : xs.length = ys.length)
    (hd : d < B) (hc : c < B) :
    let r := row d xs ys c
    r.1.length = xs.length ∧ r.2 < B ∧
      value r.1 + B^xs.length * r.2 = d*value ys + value xs + c := by
  induction xs generalizing ys c with
  | nil =>
    cases ys <;> simp_all [row,value]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      let z := d*y.toNat+x.toNat+c
      obtain ⟨l,t,e⟩ := ih ys (by simpa using len) (word_safe hd hc x y).2
      simp only [row,List.length_cons,l,true_and]
      refine ⟨t,?_⟩
      rw [value,low_nat,Nat.pow_succ',Nat.mul_assoc B, Nat.add_assoc,
        ← Nat.mul_add,e,value,value,Nat.mul_add d,Nat.mul_add B _ (_/B),
        Nat.mul_add B]
      have eq := Nat.mod_add_div z B
      rw [show d*(B*value ys) = B*(d*value ys) by ac_rfl]
      unfold z at eq
      omega

def appendCarry (r : List W × Nat) :=
  r.1 ++ (if r.2 = 0 then [] else [low r.2])

theorem carry_value {r : List W × Nat} (h : r.2 < B) :
    value (appendCarry r) = value r.1 + B^r.1.length * r.2 := by
  rw [appendCarry,value_append]
  split <;> simp_all [value,Nat.mod_eq_of_lt h]

theorem carry_length {r : List W × Nat} {k : Nat} (h : r.2 < B)
    (base : r.1.length ≤ k) (fit : value (appendCarry r) < B^k) :
    (appendCarry r).length ≤ k := by
  rw [carry_value h] at fit
  simp only [appendCarry,List.length_append]
  split
  · simpa
  · rename_i nz
    have lt : r.1.length < k := by
      apply Nat.lt_of_not_le
      intro le
      have := Nat.le_trans (Nat.pow_le_pow_right (n := B) (by decide) le)
        (Nat.le_mul_of_pos_right (B^r.1.length) (show 0 < r.2 by omega))
      omega
    simpa

def complement (ys : List W) := ys.map (fun y => low (B-1-y.toNat))

theorem complement_value (ys : List W) :
    value (complement ys) + value ys + 1 = B^ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [show complement (y::ys) = low (B-1-y.toNat) :: complement ys by rfl,
      value,value,low_nat,List.length_cons,Nat.pow_succ]
    simp only [B] at *
    omega

def combined (a b : Big) (sub : Bool) :=
  let n := max a.n b.n
  let y := pad b.v n
  row 1 (pad a.v n) (if sub then complement y else y) sub.toNat

def combine (a b : Big) (sub : Bool) : Big :=
  let r := combined a b sub
  trim ⟨if sub then r.1 else appendCarry r⟩

theorem combine_add_spec {a b : Big} (ha : BigInv a) (hb : BigInv b)
    (fit : a.val + b.val < B^68) :
    (combine a b false).val = a.val + b.val ∧ BigInv (combine a b false) := by
  let n := max a.n b.n
  have x := pad_len (xs := a.v) (n := n) (Nat.le_max_left _ _)
  have y := pad_len (xs := b.v) (n := n) (Nat.le_max_right _ _)
  let r := combined a b false
  obtain ⟨l,t,e⟩ := row_spec (pad a.v n) (pad b.v n) (d := 1) (c := 0)
    (x.trans y.symm) (by decide) (by decide)
  have ln : r.1.length = n := l.trans x
  have lt : r.2 < B := t
  have eq : value (appendCarry r) = a.val + b.val := by
    rw [carry_value lt,ln,← x]
    change value r.1 + B^(pad a.v n).length * r.2 = _
    exact e.trans (by simp [Big.val,Nat.add_comm])
  have bound : r.1.length ≤ 68 := ln ▸ Nat.max_le.mpr ⟨ha.1,hb.1⟩
  obtain ⟨v,h,_⟩ := trim_spec ⟨appendCarry r⟩ (carry_length lt bound (eq ▸ fit))
  exact ⟨v.trans eq,h⟩

theorem combine_sub_spec {a b : Big} (ha : BigInv a) (hb : BigInv b)
    (ge : b.val ≤ a.val) :
    (combine a b true).val = a.val - b.val ∧ BigInv (combine a b true) := by
  let n := max a.n b.n
  have x := pad_len (xs := a.v) (n := n) (Nat.le_max_left _ _)
  have y := pad_len (xs := b.v) (n := n) (Nat.le_max_right _ _)
  let r := combined a b true
  obtain ⟨l,_,e⟩ := row_spec (pad a.v n) (complement (pad b.v n)) (d := 1) (c := 1)
    (by simp [complement,x,y]) (by decide) (by decide)
  have ln : r.1.length = n := l.trans x
  have bound : r.1.length ≤ 68 := Nat.le_trans (Nat.le_of_eq ln) (Nat.max_le.mpr ⟨ha.1,hb.1⟩)
  obtain ⟨v,h,_⟩ := trim_spec ⟨r.1⟩ bound
  refine ⟨v.trans ?_,h⟩
  have c := complement_value (pad b.v n)
  rw [y,pad_val] at c
  rw [x,Nat.one_mul,pad_val] at e
  change value r.1 + B^n * r.2 = _ at e
  have u := value_lt r.1
  rw [ln] at u
  have ua := value_lt (pad a.v n)
  rw [x,pad_val] at ua
  change value r.1 = value a.v - value b.v
  unfold Big.val at ge
  by_cases z : r.2 = 0
  · rw [z,Nat.mul_zero] at e; omega
  have lo := Nat.le_mul_of_pos_right (B^n) (show 0 < r.2 by omega)
  by_cases k : r.2 = 1
  · rw [k,Nat.mul_one] at e; omega
  have := Nat.mul_le_mul_left (B^n) (show 2 ≤ r.2 by omega)
  omega

def shiftRow (a : Big) (count : Nat) :=
  row (2^(count%32)) (zeros a.n) a.v 0

-- The carry from limb j is the high part read by limb j+1. Descending
-- stores allow both reads to use the original digits even for an alias.
def shifted (a : Big) (count : Nat) : List W :=
  if a.n = 0 then [] else zeros (count/32) ++ appendCarry (shiftRow a count)

def shift (a : Big) (count : Nat) := trim ⟨shifted a count⟩

theorem shift_counts (count : Nat) :
    count%32 < 32 ∧ 0 < 32-count%32 ∧ 32-count%32 < 64 ∧
    2^(count%32) < B ∧ B^(count/32) * 2^(count%32) = 2^count := by
  refine ⟨by omega,by omega,by omega,Nat.pow_lt_pow_of_lt (by decide) (Nat.mod_lt _ (by decide)),?_⟩
  change (2^32)^(count/32) * 2^(count%32) = (2:Nat)^count
  rw [← Nat.pow_mul,← Nat.pow_add,Nat.div_add_mod]

theorem shift_spec {a : Big} (ha : BigInv a) {count : Nat} (fit : a.val * 2^count < B^68) :
    (shift a count).val = a.val * 2^count ∧ BigInv (shift a count) ∧
      (shifted a count).length ≤ 68 := by
  by_cases z : a.n = 0
  · rw [ha.zero.mp z,Nat.zero_mul]
    simp only [shift,shifted,if_pos z]
    exact ⟨rfl,⟨by decide,fun j hj => (Nat.not_lt_zero j hj).elim⟩,by decide⟩
  obtain ⟨_,_,_,sm,pow⟩ := shift_counts count
  obtain ⟨l,t,e⟩ := row_spec (zeros a.n) a.v (c := 0) (zeros_length _) sm (by decide)
  let r := shiftRow a count
  have ln : r.1.length = a.n := l.trans (zeros_length _)
  have lt : r.2 < B := t
  have eq : value (appendCarry r) = 2^(count%32)*a.val := by
    rw [carry_value lt,ln]
    rw [zeros_length,value_zeros,Nat.add_zero] at e
    exact e
  have eq' : value (shifted a count) = a.val * 2^count := by
    rw [shifted,if_neg z,value_append,zeros_length,value_zeros,Nat.zero_add,eq,
      ← Nat.mul_assoc,pow,Nat.mul_comm]
  let w := count/32
  have fw : B^w * value (appendCarry r) < B^68 := by
    rw [eq,← Nat.mul_assoc,pow,Nat.mul_comm]; exact fit
  have pos : 0 < a.val := Nat.pos_of_ne_zero (mt ha.zero.mpr z)
  have le : a.val ≤ value (appendCarry r) := by
    rw [eq]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hw : w ≤ 68 := by
    have := Nat.le_mul_of_pos_right (B^w) (Nat.lt_of_lt_of_le pos le)
    apply Nat.le_of_not_lt
    intro h
    have := Nat.pow_le_pow_right (n := B) (by decide) (show 68 ≤ w by omega)
    omega
  have small : value (appendCarry r) < B^(68-w) := by
    apply Nat.lt_of_mul_lt_mul_left (a := B^w)
    rw [← Nat.pow_add,Nat.add_sub_of_le hw]
    exact fw
  have base : r.1.length ≤ 68-w := ln ▸ (normal_bound ha.2).mpr (Nat.lt_of_le_of_lt le small)
  have bound : (shifted a count).length ≤ 68 := by
    have := carry_length lt base small
    rw [shifted,if_neg z,List.length_append,zeros_length]
    change w + (appendCarry r).length ≤ 68
    omega
  obtain ⟨v,h,_⟩ := trim_spec ⟨shifted a count⟩ bound
  exact ⟨v.trans eq',h,bound⟩

-- p is the overlapping part of the preceding row. The first output
-- digit is final and the remaining digits feed the next iteration.
def rows (ys : List W) : List W → List W → List W
  | [],p => p
  | x::xs,p =>
    let r := row x.toNat p ys 0
    let t := r.1 ++ [low r.2]
    t.headD 0 :: rows ys xs t.tail

theorem rows_spec (xs ys p : List W) (h : p.length = ys.length) :
    (rows ys xs p).length = xs.length + ys.length ∧
    value (rows ys xs p) = value xs * value ys + value p := by
  induction xs generalizing p with
  | nil => simp [rows,value,h]
  | cons x xs ih =>
    let r := row x.toNat p ys 0
    let t := r.1 ++ [low r.2]
    obtain ⟨l,b,e⟩ := row_spec p ys h (digit_lt x) (c := 0) (by decide)
    have len : t.length = ys.length+1 := by simp [t,r,l,h]
    have te : value t = x.toNat * value ys + value p := by
      rw [value_append]
      have digit : value [low r.2] = r.2 := by
        simp [value,Nat.mod_eq_of_lt (show r.2 < B from b)]
      rw [digit,show r.1.length = p.length from l]
      exact e.trans (Nat.add_zero _)
    have splitVal : (t.headD 0).toNat + B * value t.tail = value t := by
      cases ht : t with
      | nil => simp [ht] at len
      | cons => rfl
    obtain ⟨ll,ee⟩ := ih t.tail (by simp [len])
    rw [rows]
    change (t.headD 0 :: rows ys xs t.tail).length = _ ∧
      value (t.headD 0 :: rows ys xs t.tail) = _
    rw [List.length_cons,ll,List.length_cons,value,ee,value,Nat.add_mul,Nat.mul_add,
      Nat.mul_assoc B (value xs)]
    constructor
    · omega
    · omega

def product (x y : U) :=
  trim ⟨rows (init y).v (init x).v (zeros (init y).n)⟩

theorem product_spec (x y : U) :
    (product x y).val = x.toNat * y.toNat ∧ (product x y).n ≤ 4 ∧ BigInv (product x y) := by
  obtain ⟨vx,lx,_⟩ := init_spec x
  obtain ⟨vy,ly,_⟩ := init_spec y
  let p := rows (init y).v (init x).v (zeros (init y).n)
  obtain ⟨l,e⟩ := rows_spec (init x).v (init y).v (zeros (init y).n) (zeros_length _)
  have len : p.length ≤ 4 := by
    change p.length = (init x).n + (init y).n at l
    omega
  obtain ⟨v,h,k⟩ := trim_spec ⟨p⟩ (Nat.le_trans len (by decide))
  rw [value_zeros,Nat.add_zero] at e
  exact ⟨v.trans (e.trans (by rw [← vx,← vy]; rfl)),Nat.le_trans k len,h⟩

theorem length_upper {a : Big} (h : BigInv a) : a.val < 2^length a := by
  by_cases z : a.val = 0
  · rw [z]; exact Nat.two_pow_pos _
  · exact ((length_spec h).2 (by omega)).2

theorem length_le {a : Big} (h : BigInv a) {k : Nat} : length a ≤ k ↔ a.val < 2^k := by
  constructor
  · exact fun le => Nat.lt_of_lt_of_le (length_upper h) (Nat.pow_le_pow_right (by decide) le)
  · intro lt
    apply Nat.le_of_not_lt
    intro gt
    have nz : 0 < a.val := by have := (length_spec h).1; omega
    exact Nat.not_le_of_lt lt (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (show k ≤ length a-1 by omega)) ((length_spec h).2 nz).1)

theorem length_eq {a : Big} (h : BigInv a) : length a = bitCount a.val := by
  by_cases z : a.val = 0
  · rw [(length_spec h).1.mpr z,z]; rfl
  have lt := (length_le h (k := a.val.log2))
  have le := (length_le h).mpr (Nat.lt_log2_self (n := a.val))
  have := Nat.log2_self_le z
  rw [bitCount,if_neg z]
  omega

theorem capacity : B^68 = 2^2176 := by rw [show B = 2^32 by decide,← Nat.pow_mul]

def divideLoop (q : Big) : Nat → Big → Nat × Big
  | 0,p => (0,p)
  | j+1,p =>
    let t := shift q j
    if compare p t ≥ 0 then
      let r := divideLoop q j (combine p t true)
      (2^j + r.1,r.2)
    else divideLoop q j p

def divide (p q : Big) : U × Big :=
  let r := divideLoop q (length p + 1 - length q) p
  (BitVec.ofNat 64 r.1,r.2)

theorem divide_loop {q : Big} (hq : BigInv q) (j : Nat) (p : Big) (hp : BigInv p)
    (lt : p.val < q.val * 2^j) (fit : j = 0 ∨ length q + (j-1) ≤ 2176) :
    let r := divideLoop q j p
    p.val = r.1*q.val + r.2.val ∧ r.2.val < q.val ∧ BigInv r.2 ∧ r.1 < 2^j := by
  induction j generalizing p with
  | zero => simpa [divideLoop] using And.intro lt hp
  | succ j ih =>
    have b : q.val * 2^j < B^68 := by
      rw [capacity]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (length_upper hq) (Nat.two_pow_pos j))
        (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨eq,inv,_⟩ := shift_spec hq b
    have test := (compare_spec hp inv).1
    have fit' : j = 0 ∨ length q + (j-1) ≤ 2176 := by omega
    rw [Nat.pow_succ,← Nat.mul_assoc] at lt
    rw [divideLoop]
    dsimp only
    split
    · have ge : (shift q j).val ≤ p.val := by omega
      obtain ⟨e,h⟩ := combine_sub_spec hp inv ge
      obtain ⟨res,rem,ok,small⟩ := ih _ h (by omega) fit'
      dsimp only
      rw [Nat.add_mul,Nat.mul_comm (2^j),Nat.pow_succ]
      exact ⟨by omega,rem,ok,by omega⟩
    · obtain ⟨res,rem,ok,small⟩ := ih p hp (by omega) fit'
      exact ⟨res,rem,ok,Nat.lt_trans small (Nat.pow_lt_pow_of_lt (by decide) (by omega))⟩

theorem divide_spec {p q : Big} (hp : BigInv p) (hq : BigInv q) (pos : 0 < q.val)
    (gap : length p - length q < 64) :
    let r := divide p q
    p.val = r.1.toNat*q.val + r.2.val ∧ r.2.val < q.val ∧ BigInv r.2 := by
  let j := length p + 1 - length q
  have lp := (length_le hp).mpr (capacity ▸ hp.bound)
  have lq : 0 < length q := by have := (length_spec hq).1; omega
  have lt : p.val < q.val * 2^j := by
    apply Nat.lt_of_lt_of_le (length_upper hp)
    have le := Nat.mul_le_mul_right (2^j) ((length_spec hq).2 pos).1
    rw [← Nat.pow_add] at le
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold j; omega)) le
  obtain ⟨e,r,h,u⟩ := divide_loop hq j p hp lt (by unfold j; omega)
  have sm := Nat.lt_of_lt_of_le u (Nat.pow_le_pow_right (j := 64) (by decide) (by unfold j; omega))
  simp only [divide,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt sm]
  exact ⟨e,r,h⟩

theorem drop_value (xs : List W) (i : Nat) :
    value (xs.drop i) = value xs / B^i := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp [value]
    | cons x xs =>
      rw [List.drop_succ_cons,ih,Nat.pow_succ',← Nat.div_div_eq_div_mul,value,
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (digit_lt _),Nat.zero_add]

theorem take_value (xs : List W) (i : Nat) :
    value (xs.take i) = value xs % B^i := by
  induction i generalizing xs with
  | zero => simp [value,Nat.mod_one]
  | succ i ih =>
    cases xs with
    | nil => simp [value]
    | cons x xs =>
      rw [List.take_succ_cons, value,ih,value,Nat.pow_succ',Nat.mod_mul,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (digit_lt _),
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (digit_lt _),Nat.zero_add]

-- Concatenating up to three little-endian words before dropping the
-- low bits includes the third limb exactly when the offset is unaligned.
def window (a : Big) (offset : Nat) : U :=
  let b := offset % 32
  let words := (a.v.drop (offset/32)).take (if b = 0 then 2 else 3)
  BitVec.ofNat 64 (value words / 2^b)

theorem window_spec (a : Big) (offset : Nat) :
    (window a offset).toNat = a.val / 2^offset % 2^64 := by
  simp only [window,BitVec.toNat_ofNat,take_value,drop_value]
  have d : 2^(offset%32) * 2^64 ∣ B^(if offset%32 = 0 then 2 else 3) := by
    rw [← Nat.pow_add,show B = 2^32 by decide,← Nat.pow_mul]
    apply Nat.pow_dvd_pow
    split <;> omega
  rw [← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ d,Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul,(shift_counts offset).2.2.2.2]
  rfl

def sticky (a : Big) (cut : Nat) : Bool :=
  let i := cut / 32
  (a.v.take i).any (fun w => w.toNat != 0) ||
    ((a.v.drop i).headD 0).toNat % 2^(cut%32) != 0

theorem any_zero (xs : List W) :
    xs.any (fun w => w.toNat != 0) = false ↔ value xs = 0 := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [List.any_cons,Bool.or_eq_false_iff, bne_eq_false_iff_eq,ih,value,B]
    omega

theorem sticky_spec (a : Big) (cut : Nat) :
    sticky a cut = false ↔ a.val % 2^cut = 0 := by
  have head (xs : List W) : (xs.headD 0).toNat = value xs % B := by
    cases xs with
    | nil => rfl
    | cons x xs => rw [value,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (digit_lt _)]; rfl
  have d : 2^(cut%32) ∣ B := Nat.pow_dvd_pow 2 (show cut%32 ≤ 32 by omega)
  simp only [sticky,Bool.or_eq_false_iff,bne_eq_false_iff_eq,any_zero,head,Nat.mod_mod_of_dvd _ d,
    drop_value,take_value,Big.val]
  rw [← (shift_counts cut).2.2.2.2,Nat.mod_mul,Nat.add_eq_zero_iff,Nat.mul_eq_zero]
  simp [Nat.ne_of_gt (Nat.pow_pos (show 0 < B by decide) (n := cut/32))]

end Dual.Runtime
