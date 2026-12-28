-- SPDX-License-Identifier: Apache-2.0
import FloatArithmetic
import FloatConvert

namespace Dual.Runtime
open IEEE

inductive FP where
  | add (t : Format)
  | sub (t : Format)
  | mul (t : Format)
  | div (t : Format)
  | cmp (t : Format) (op : Pred)
  | width (t dst : Format)
  | fromInt (t : Format) (w : Width) (sg : Bool)
  | toInt (t : Format) (w : Width) (sg : Bool)
  deriving DecidableEq

def FP.outBits : FP → Nat
  | .add t | .sub t | .mul t | .div t | .width _ t | .fromInt t _ _ => t.width
  | .cmp .. => 32
  | .toInt _ w _ => w.bits

def FP.binary : FP → Bool
  | .add _ | .sub _ | .mul _ | .div _ | .cmp .. => true
  | .width .. | .fromInt .. | .toInt .. => false

def FP.inputBits : FP → Nat
  | .add t | .sub t | .mul t | .div t | .width t _ | .toInt t _ _ | .cmp t _ => t.width
  | .fromInt _ w _ => w.bits

def FP.body (mode : RoundMode) (x y : Nat) : FP → Result
  | .add t => arithmetic t mode 0 x y
  | .sub t => arithmetic t mode 1 x y
  | .mul t => arithmetic t mode 2 x y
  | .div t => arithmetic t mode 3 x y
  | .cmp t op => predicate t op x y
  | .width t dst => change t dst mode x
  | .fromInt t w sg => Runtime.fromInt t mode w sg x
  | .toInt t w sg => Runtime.toInt t w sg x

def FP.math (mode : RoundMode) (x y : Nat) : FP → Result
  | .add t => ieeeAdd t mode x y
  | .sub t => ieeeSub t mode x y
  | .mul t => ieeeMul t mode x y
  | .div t => ieeeDiv t mode x y
  | .cmp t op => ieeeCmp t op x y
  | .width t dst => ieeeCast t dst mode x
  | .fromInt t w sg => ieeeFromInt t mode w sg x
  | .toInt t w sg => ieeeToInt t w sg x

def FP.run (op : FP) (mode : RoundMode) (x y : Nat) : Result :=
  let r := op.body mode x y
  ⟨r.bits % 2^op.outBits,r.flags⟩

theorem FP.fits (op : FP) (mode : RoundMode) (x y : Nat) :
    (op.math mode x y).bits < 2^op.outBits := by
  cases op with
  | add t | sub t => exact add_fit _ _ _ _ _ _
  | mul t => exact mul_fit _ _ _ _
  | div t => exact div_fit _ _ _ _
  | cmp t p => exact cmp_fit _ _ _ _
  | width t dst => exact cast_fit _ _ _ _
  | fromInt t w sg => exact round_fit _ _ _ _ _ _ (by decide)
  | toInt t w sg => exact toInt_fit _ _ _ _

theorem FP.run_correct (op : FP) (mode : RoundMode) (x y : Nat) (hx : x < 2^op.inputBits) :
    op.run mode x y = op.math mode x y := by
  have body : op.body mode x y = op.math mode x y := by
    cases op with
    | add t => exact addition _ _ _ _
    | sub t => exact subtraction _ _ _ _
    | mul t => exact mul_spec _ _ _ _
    | div t => exact div_spec _ _ _ _
    | cmp t p => exact predicate_spec _ _ _ _
    | width t dst => exact change_spec _ _ _ _
    | fromInt t w sg => exact from_int_spec _ _ _ _ hx
    | toInt t w sg => exact to_int_spec _ _ _ _
  simp only [FP.run,body,Nat.mod_eq_of_lt (op.fits mode x y)]

theorem add_f32_correct (mode : RoundMode) (x y : BitVec 32) :
    (FP.add .f32).run mode x.toNat y.toNat =
      ieeeAdd .f32 mode x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem sub_f32_correct (mode : RoundMode) (x y : BitVec 32) :
    (FP.sub .f32).run mode x.toNat y.toNat =
      ieeeSub .f32 mode x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem mul_f32_correct (mode : RoundMode) (x y : BitVec 32) :
    (FP.mul .f32).run mode x.toNat y.toNat =
      ieeeMul .f32 mode x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem div_f32_correct (mode : RoundMode) (x y : BitVec 32) :
    (FP.div .f32).run mode x.toNat y.toNat =
      ieeeDiv .f32 mode x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem cmp_eq_f32_correct (mode : RoundMode) (x y : BitVec 32) :
    (FP.cmp .f32 .eq).run mode x.toNat y.toNat =
      ieeeCmp .f32 .eq x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem cmp_ne_f32_correct (mode : RoundMode) (x y : BitVec 32) :
    (FP.cmp .f32 .ne).run mode x.toNat y.toNat =
      ieeeCmp .f32 .ne x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem cmp_lt_f32_correct (mode : RoundMode) (x y : BitVec 32) :
    (FP.cmp .f32 .lt).run mode x.toNat y.toNat =
      ieeeCmp .f32 .lt x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem cmp_le_f32_correct (mode : RoundMode) (x y : BitVec 32) :
    (FP.cmp .f32 .le).run mode x.toNat y.toNat =
      ieeeCmp .f32 .le x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem cmp_gt_f32_correct (mode : RoundMode) (x y : BitVec 32) :
    (FP.cmp .f32 .gt).run mode x.toNat y.toNat =
      ieeeCmp .f32 .gt x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem cmp_ge_f32_correct (mode : RoundMode) (x y : BitVec 32) :
    (FP.cmp .f32 .ge).run mode x.toNat y.toNat =
      ieeeCmp .f32 .ge x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem cmp_unordered_f32_correct (mode : RoundMode) (x y : BitVec 32) :
    (FP.cmp .f32 .unordered).run mode x.toNat y.toNat =
      ieeeCmp .f32 .unordered x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem fwidth_f32_f64_correct (mode : RoundMode) (x : BitVec 32) :
    (FP.width .f32 .f64).run mode x.toNat 0 =
      ieeeCast .f32 .f64 mode x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem sitof_i32_f32_correct (mode : RoundMode) (x : BitVec 32) :
    (FP.fromInt .f32 .i32 true).run mode x.toNat 0 =
      ieeeFromInt .f32 mode .i32 true x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem ftosi_f32_i32_correct (mode : RoundMode) (x : BitVec 32) :
    (FP.toInt .f32 .i32 true).run mode x.toNat 0 =
      ieeeToInt .f32 .i32 true x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem uitof_i32_f32_correct (mode : RoundMode) (x : BitVec 32) :
    (FP.fromInt .f32 .i32 false).run mode x.toNat 0 =
      ieeeFromInt .f32 mode .i32 false x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem ftoui_f32_i32_correct (mode : RoundMode) (x : BitVec 32) :
    (FP.toInt .f32 .i32 false).run mode x.toNat 0 =
      ieeeToInt .f32 .i32 false x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem sitof_i64_f32_correct (mode : RoundMode) (x : BitVec 64) :
    (FP.fromInt .f32 .i64 true).run mode x.toNat 0 =
      ieeeFromInt .f32 mode .i64 true x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem ftosi_f32_i64_correct (mode : RoundMode) (x : BitVec 32) :
    (FP.toInt .f32 .i64 true).run mode x.toNat 0 =
      ieeeToInt .f32 .i64 true x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem uitof_i64_f32_correct (mode : RoundMode) (x : BitVec 64) :
    (FP.fromInt .f32 .i64 false).run mode x.toNat 0 =
      ieeeFromInt .f32 mode .i64 false x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem ftoui_f32_i64_correct (mode : RoundMode) (x : BitVec 32) :
    (FP.toInt .f32 .i64 false).run mode x.toNat 0 =
      ieeeToInt .f32 .i64 false x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem add_f64_correct (mode : RoundMode) (x y : BitVec 64) :
    (FP.add .f64).run mode x.toNat y.toNat =
      ieeeAdd .f64 mode x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem sub_f64_correct (mode : RoundMode) (x y : BitVec 64) :
    (FP.sub .f64).run mode x.toNat y.toNat =
      ieeeSub .f64 mode x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem mul_f64_correct (mode : RoundMode) (x y : BitVec 64) :
    (FP.mul .f64).run mode x.toNat y.toNat =
      ieeeMul .f64 mode x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem div_f64_correct (mode : RoundMode) (x y : BitVec 64) :
    (FP.div .f64).run mode x.toNat y.toNat =
      ieeeDiv .f64 mode x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem cmp_eq_f64_correct (mode : RoundMode) (x y : BitVec 64) :
    (FP.cmp .f64 .eq).run mode x.toNat y.toNat =
      ieeeCmp .f64 .eq x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem cmp_ne_f64_correct (mode : RoundMode) (x y : BitVec 64) :
    (FP.cmp .f64 .ne).run mode x.toNat y.toNat =
      ieeeCmp .f64 .ne x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem cmp_lt_f64_correct (mode : RoundMode) (x y : BitVec 64) :
    (FP.cmp .f64 .lt).run mode x.toNat y.toNat =
      ieeeCmp .f64 .lt x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem cmp_le_f64_correct (mode : RoundMode) (x y : BitVec 64) :
    (FP.cmp .f64 .le).run mode x.toNat y.toNat =
      ieeeCmp .f64 .le x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem cmp_gt_f64_correct (mode : RoundMode) (x y : BitVec 64) :
    (FP.cmp .f64 .gt).run mode x.toNat y.toNat =
      ieeeCmp .f64 .gt x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem cmp_ge_f64_correct (mode : RoundMode) (x y : BitVec 64) :
    (FP.cmp .f64 .ge).run mode x.toNat y.toNat =
      ieeeCmp .f64 .ge x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem cmp_unordered_f64_correct (mode : RoundMode) (x y : BitVec 64) :
    (FP.cmp .f64 .unordered).run mode x.toNat y.toNat =
      ieeeCmp .f64 .unordered x.toNat y.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem fwidth_f64_f32_correct (mode : RoundMode) (x : BitVec 64) :
    (FP.width .f64 .f32).run mode x.toNat 0 =
      ieeeCast .f64 .f32 mode x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem sitof_i32_f64_correct (mode : RoundMode) (x : BitVec 32) :
    (FP.fromInt .f64 .i32 true).run mode x.toNat 0 =
      ieeeFromInt .f64 mode .i32 true x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem ftosi_f64_i32_correct (mode : RoundMode) (x : BitVec 64) :
    (FP.toInt .f64 .i32 true).run mode x.toNat 0 =
      ieeeToInt .f64 .i32 true x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem uitof_i32_f64_correct (mode : RoundMode) (x : BitVec 32) :
    (FP.fromInt .f64 .i32 false).run mode x.toNat 0 =
      ieeeFromInt .f64 mode .i32 false x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem ftoui_f64_i32_correct (mode : RoundMode) (x : BitVec 64) :
    (FP.toInt .f64 .i32 false).run mode x.toNat 0 =
      ieeeToInt .f64 .i32 false x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem sitof_i64_f64_correct (mode : RoundMode) (x : BitVec 64) :
    (FP.fromInt .f64 .i64 true).run mode x.toNat 0 =
      ieeeFromInt .f64 mode .i64 true x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem ftosi_f64_i64_correct (mode : RoundMode) (x : BitVec 64) :
    (FP.toInt .f64 .i64 true).run mode x.toNat 0 =
      ieeeToInt .f64 .i64 true x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem uitof_i64_f64_correct (mode : RoundMode) (x : BitVec 64) :
    (FP.fromInt .f64 .i64 false).run mode x.toNat 0 =
      ieeeFromInt .f64 mode .i64 false x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

theorem ftoui_f64_i64_correct (mode : RoundMode) (x : BitVec 64) :
    (FP.toInt .f64 .i64 false).run mode x.toNat 0 =
      ieeeToInt .f64 .i64 false x.toNat :=
  FP.run_correct _ _ _ _ x.isLt

end Dual.Runtime
