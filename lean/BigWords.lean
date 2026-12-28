-- SPDX-License-Identifier: Apache-2.0
import BigIntProof

namespace Dual.Runtime

def countLoop (x : Nat) : Nat :=
  if x = 0 then 0 else countLoop (x/2)+1
decreasing_by omega

theorem count_loop (x : Nat) : countLoop x = bitCount x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [countLoop]
    split
    · simp [bitCount, *]
    · rw [ih (x/2) (by omega),bitCount,bitCount,if_neg ‹x ≠ 0›]
      conv => rhs; rw [Nat.log2]
      split <;> split <;> omega

theorem complement_word (x : W) : low (B-1-x.toNat) = ~~~x := by
  apply BitVec.eq_of_toNat_eq
  rw [low_nat,Nat.mod_eq_of_lt (by unfold B; omega),BitVec.toNat_not]

theorem or_quotient_bit {j m : Nat} (lt : m < 2^j) :
    (m ||| 2^j) = 2^j + m := by
  rw [Nat.or_comm]
  simpa using (Nat.two_pow_add_eq_or_of_lt lt 1).symm

def high (x : W) (b : Nat) := x.toNat >>> (32-b)

def shiftDigits (b : Nat) : List W → Nat → List W × Nat
  | [],c => ([],c)
  | x::xs,c =>
    let r := shiftDigits b xs (high x b)
    (low ((x.toNat <<< b) ||| c) :: r.1,r.2)

theorem high_spec (x : W) {b c : Nat} (hb : b < 32) (hc : c < 2^b) :
    high x b < 2^b ∧ (2^b*x.toNat+c)/B = high x b := by
  have pow : 2^b * 2^(32-b) = B := by
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  rw [high,Nat.shiftRight_eq_div_pow]
  constructor
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),pow]
    exact digit_lt _
  · rw [← pow,← Nat.div_div_eq_div_mul,Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hc,Nat.add_zero]

theorem shift_digits (xs : List W) {b c : Nat} (hb : b < 32) (hc : c < 2^b) :
    row (2^b) (zeros xs.length) xs c = shiftDigits b xs c := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨lt,eq⟩ := high_spec x hb hc
    rw [List.length_cons,show zeros (xs.length+1) = 0::zeros xs.length by rfl,row,shiftDigits]
    simp only [show (0 : W).toNat = 0 by rfl,Nat.add_zero,eq,ih lt,Nat.shiftLeft_eq,Nat.mul_comm x.toNat]
    rw [Nat.two_pow_add_eq_or_of_lt hc]

def shiftC (a : Big) (count : Nat) : Big :=
  if a.n = 0 then ⟨[]⟩
  else trim ⟨zeros (count/32) ++ appendCarry (shiftDigits (count%32) a.v 0)⟩

theorem shiftC_eq (a : Big) (count : Nat) : shiftC a count = shift a count := by
  unfold shiftC shift shifted shiftRow
  split
  · rfl
  · unfold Big.n; rw [shift_digits a.v (Nat.mod_lt _ (by decide)) (Nat.two_pow_pos _)]

def win3 (x y z b : Nat) :=
  let lo := (x ||| (y <<< 32)) >>> b
  if b = 0 then lo else lo ||| (z <<< (64-b))

theorem win3_spec {x y z b : Nat} (hx : x < B) (hy : y < B) (hb : b < 32) :
    win3 x y z b % 2^64 = (x + B*(y+B*z)) / 2^b % 2^64 := by
  have lo : x+B*y < 2^64 := by unfold B at *; omega
  have or : x ||| (y <<< 32) = x+B*y := by
    rw [Nat.or_comm,Nat.shiftLeft_eq,Nat.mul_comm y,← Nat.two_pow_add_eq_or_of_lt hx,Nat.add_comm]
  have e : x+B*(y+B*z) = x+B*y + 2^64*z := by unfold B; omega
  rw [win3,or,e,Nat.shiftRight_eq_div_pow]
  split
  · subst b
    simp [Nat.add_mul_mod_self_left]
  · have pow : 2^64 = 2^b*2^(64-b) := by
      rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
    have l : (x+B*y)/2^b < 2^(64-b) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.mul_comm (2^_),← pow]; exact lo
    rw [Nat.shiftLeft_eq,Nat.mul_comm z,Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt l]
    conv => rhs; lhs; lhs; rhs; rw [pow,Nat.mul_assoc]
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.add_comm (2^(64-b)*z)]

def limb (a : Big) (i : Nat) :=
  if i < DC_LIMBS ∧ i < a.n then ((a.v.drop i).headD 0).toNat else 0

theorem limb_spec {a : Big} (ha : BigInv a) (i : Nat) :
    limb a i = ((a.v.drop i).headD 0).toNat := by
  rw [limb]
  split
  · rfl
  · have h := ha.1
    have le : a.v.length ≤ i := by change a.n ≤ i; omega
    rw [List.drop_eq_nil_of_le le]; rfl

def windowC (a : Big) (offset : Nat) : U :=
  let i := offset/32
  BitVec.ofNat 64 (win3 (limb a i) (limb a (i+1)) (limb a (i+2)) (offset%32))

theorem win_digits (xs : List W) :
    value (xs.take 3) = (xs.headD 0).toNat +
      B*(((xs.drop 1).headD 0).toNat + B*((xs.drop 2).headD 0).toNat) := by
  rcases xs with _|⟨x,_|⟨y,_|⟨z,xs⟩⟩⟩ <;> simp [value]

theorem windowC_eq {a : Big} (ha : BigInv a) (offset : Nat) :
    windowC a offset = window a offset := by
  let b := offset%32
  let i := offset/32
  have le : b < 32 := Nat.mod_lt _ (by decide)
  have dv : 2^b * 2^64 ∣ B^3 := by
    rw [← Nat.pow_add,show B = 2^32 by decide,← Nat.pow_mul]
    exact Nat.pow_dvd_pow 2 (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [windowC,BitVec.toNat_ofNat,limb_spec ha,window_spec]
  rw [win3_spec (digit_lt _) (digit_lt _) le]
  have e := win_digits (a.v.drop i)
  rw [List.drop_drop,List.drop_drop] at e
  rw [← e,take_value,drop_value,← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dv,
    Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul]
  rw [show B^i * 2^b = 2^offset from (shift_counts offset).2.2.2.2]; rfl

end Dual.Runtime
