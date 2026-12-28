-- SPDX-License-Identifier: Apache-2.0
import Cells
import Local

namespace Dual

theorem cursor_align (x : W) (k : Nat) (_hk : k = 3 ∨ k = 4)
    (fit : x.toNat + (2^k-1) < 2^64) :
    (x + word (2^k-1)) &&& -word (2^k) = word (roundUp x.toNat (2^k)) := by
  rw [power_mask]
  apply BitVec.eq_of_toNat_eq
  have lo : 2^k-1 < 2^64 := by omega
  simp only [word,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_add,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt fit,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow,roundUp,show x.toNat+2^k-1 = x.toNat+(2^k-1) by
      have := Nat.pow_pos (n := k) (by decide : 0 < 2); omega]

theorem selectAddress_run {v : Words} {reg stack : W} (take : Bool)
    (mask : v (-48) = some (cursorMask take)) (hr : v (-72) = some reg) (hs : v (-64) = some stack) :
    ∃ out, Calc v (CursorAction.selectAddress.flatMap CursorAction.code) out ∧
      out (-72) = some (if take then reg else stack) := by
  have h := binary_run (.scalar .band) (d := -72) (by decide) hr mask
  have k := h.append (imm_run (.scalar .bxor) (d := -80) (by decide)
    (e := -48) (x := cursorMask take) (by simp [setWord,mask]) (by decide) (-1))
  have g := k.append (binary_run (.scalar .band) (d := -80) (by decide)
    (e := -80) rfl (f := -64) (y := stack) (by simp [setWord,hs]))
  have z := g.append (binary_run (.scalar .bor) (d := -72) (by decide) (e := -72) (f := -80) rfl rfl)
  have code : CursorAction.selectAddress.flatMap CursorAction.code =
      binary (-72) "and" (-72) (-48) ++ imm (-80) "xor" (-48) (-1) ++
      binary (-80) "and" (-80) (-64) ++ binary (-72) "or" (-72) (-80) := by
    simp only [CursorAction.selectAddress,CursorAction.binList,CursorAction.immCell,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,CursorAction.code,imm,List.append_assoc]
    rfl
  rw [code]
  refine ⟨_,z,?_⟩
  rw [← select_address]
  rfl

theorem align_run {v : Words} {x : W} (input : v (-8) = some x) (k : Nat) (hk : k = 3 ∨ k = 4)
    (fit : x.toNat + (2^k-1) < 2^64) :
    let n := ((2^k : Nat) : Int)
    ∃ out, Calc v (imm (-56) "add" (-8) (n-1) ++ imm (-56) "and" (-56) (-n)) out ∧
      out (-56) = some (word (roundUp x.toNat (2^k))) := by
  let n := ((2^k : Nat) : Int)
  have h := imm_run (.scalar .add) (d := -56) (by decide) input (by decide) (n-1)
  have g := h.append (imm_run (.scalar .band) (d := -56) (by decide) (e := -56) rfl (by decide) (-n))
  refine ⟨_,g,?_⟩
  rw [← cursor_align x k hk fit]
  rcases hk with rfl|rfl <;> rfl

end Dual
