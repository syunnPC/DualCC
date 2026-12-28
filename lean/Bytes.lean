-- SPDX-License-Identifier: Apache-2.0
import Frames

namespace Dual

theorem blit_outside {m : Memory} {dst src n j : Nat} (off : j < dst ∨ dst+n ≤ j) :
    blit m dst src n j = m j := if_neg (by omega)

theorem blit_inside (m : Memory) (dst src : Nat) {n j : Nat} (h : j < n) :
    blit m dst src n (dst+j) = m (src+j) := by simp [blit,h,show dst+j-dst = j by omega]

theorem blit_zero (m : Memory) (dst src : Nat) : blit m dst src 0 = m := by
  funext j; exact blit_outside (by omega)

theorem readLE_exists {m : Memory} {p n : Nat} (init : ∀ i < n, (m (p+i)).isSome = true) :
    ∃ x, readLE m p n = some x := by
  induction n generalizing p with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (init 0 (by omega))
    obtain ⟨x,hx⟩ := ih (p := p+1) (fun i hi => by rw [Nat.add_assoc]; exact init _ (by omega))
    rw [Nat.add_zero] at hb
    exact ⟨_,by simp only [readLE,hb,hx]; rfl⟩

theorem readLE_byte {m : Memory} {p n x i : Nat} (h : readLE m p n = some x) (hi : i < n) :
    m (p+i) = some (x / 256^i).toUInt8 := by
  induction n generalizing p x i with
  | zero => omega
  | succ n ih =>
    simp only [readLE,bind,Option.bind_eq_some,pure,Option.some.injEq] at h
    obtain ⟨b,hb,v,hv,rfl⟩ := h
    have hb' := b.toNat_lt
    cases i with
    | zero =>
      rw [Nat.add_zero,hb]
      congr 1
      apply UInt8.toNat_inj.mp
      simp [Nat.toUInt8,UInt8.toNat_ofNat']
    | succ i =>
      rw [show p+i.succ = p+1+i by omega,ih hv (by omega),Nat.pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hb',Nat.zero_add]

theorem blit_word {m : Memory} {p n x : Nat} (h : readLE m p n = some x) (d : Nat) :
    blit m d p n = writeLE m d n x := by
  funext j
  unfold blit writeLE
  split
  · exact readLE_byte h (by omega)
  · rfl

theorem blit_step {m : Memory} {src dst pos w x : Nat} (read : readLE m (src+pos) w = some x) :
    writeLE (blit m dst src pos) (dst+pos) w x = blit m dst src (pos+w) := by
  funext j
  by_cases h : dst+pos ≤ j ∧ j < dst+pos+w
  · rw [writeLE,if_pos h,blit,if_pos (show dst ≤ j ∧ j < dst+(pos+w) by omega),
      show src+(j-dst) = src+pos+(j-(dst+pos)) by omega]
    exact (readLE_byte read (by omega)).symm
  · rw [writeLE,if_neg h]
    simp only [blit]
    split <;> split <;> first | rfl | omega

def DisjointBytes (p n q k : Nat) := p+n ≤ q ∨ q+k ≤ p

structure Span (st : Storage) (p : W) (n : Nat) (store : Bool) : Prop where
  size : p.toNat+n ≤ 2^64
  perm : ∀ j < n, (if store then st.wr else st.rd) (p.toNat+j) = true
  silent : ∀ j < n, st.obs (p.toNat+j) = false

theorem cell_nat (base : W) (off : Int) (j : Nat)
    (h : (cell base off).toNat+j < 2^64) :
    (cell base (off+j)).toNat = (cell base off).toNat+j := by
  have e : cell base (off+j) = cell base off + word j := by
    rw [cell,cell,residue_word,residue_word,BitVec.ofInt_add,BitVec.ofInt_natCast,BitVec.add_assoc]; rfl
  rw [e,BitVec.toNat_add,show (word j).toNat = j from Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt h]

end Dual
