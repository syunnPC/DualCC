-- SPDX-License-Identifier: Apache-2.0
import Verify
import HelperBridge
import BigWords
import IntegralMath
import ABISpec
import C11Model

namespace Dual.Ledger

-- Exports retain each simulation's state relation and environmental hypotheses.
export Dual (packet_chain no_dispatch site_sim site_with_services normalize_sim
  lower_coverage lower_layout_exact parse_ir_roundtrip accepted_lower_roundtrip
  accepted_observations verify_sound image_identity)
export Dual.Interproc (accepted_execution_X accepted_execution_A verified_linux_run)
export Dual.Startup (lower_dso_record)
export Dual.Runtime (d_memmove_correct d_memset_correct copy_ir_correct fill_ir_correct
  shift_spec product_spec divide_spec pack_correct)
export Dual.IEEE (decode_encodeFinite rounded_encoding inexact_iff tiny_iff overflow_iff)
export Dual.Runtime.FP (run_correct)
export Dual.Helper (call_execution)
export Dual.Decimal (sticky_800_exact sticky_conversion decimal_exact hex_exact hex_sticky
  decimal_pack literal_correct decimal_capacity parse_decimal parse_hex decimal_digits decimal_increment)
export Dual.C11 (lp64 promotes_exactly conversions double_types struct_bounds union_bounds
  narrow_field fresh_after_zero flexible_tail promoted_field promoted_alignment)
export Dual.ABISpec (hfa_valid variadic_image classify_conforms signature_conforms)
export Dual.Math (root_bits sqrt_correct fma_correct remquo_register remainder_correct
  classify_correct sign_correct copysign_correct extrema_correct fdim_correct ilogb_correct
  logb_correct frexp_exact scalbn_correct nextafter_correct nextafter_adjacent
  nexttowardf_direction narrow_equal trunc_exact modf_correct integral_exact floor_ceil
  rint_nearbyint long_rounding)

-- Consequences of acceptance that need no execution or source-level assumptions.
theorem verified_stack {ir dump x a c} (h : verify ir dump x a = .ok c) :
    Artifact ir dump x a c ∧ Checked c ∧
    machines c.m.win x a = true ∧ x.size = a.size ∧
    (∀ j < x.size, j ≠ machine c.m.win → j ≠ machine c.m.win+1 → x[j]? = a[j]?) ∧
    (mappedText c.m x c.cfg).data = (mappedText c.m a c.cfg).data ∧
    readLower (printLower c.m c.out) = .ok c.out.text ∧
    (∀ s ∈ c.out.sites,
      (∀ e ∈ s.edges, c.out.boundaries.contains e = true) ∧
      ∃ obs, projectX s.pc (raw s.code) = some obs ∧ projectA s.pc (raw s.code) = some obs ∧
        declared c.m (normalizedFunctions c.m) c.out.link s obs = true) ∧
    (∀ sig arm depth, ABISpec.Signature c.m sig arm (plan c.m sig arm depth)) := by
  have art := verify_sound h
  obtain ⟨_,_,_,_,_,_,_,_,_,pair,_⟩ := verify_sound h
  obtain ⟨mach,size,bytes⟩ := image_identity pair
  obtain ⟨text,edges⟩ := paired_boundaries art
  exact ⟨art,art.checked,mach,size,bytes,text,accepted_lower_roundtrip h,
    fun s hs => ⟨edges s hs,verified_control h hs⟩,signature_conforms c.m⟩

end Dual.Ledger
