import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Common
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCommon
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingToL1

open OrdinaryV89

namespace ShiftLimits.Coding.Common

universe u

theorem absoluteError_le_sqrt : CommonSpec.absoluteErrorBound.{u} :=
  CodingToL1.absoluteError_le_sqrt

theorem absoluteCode_of_squaredCode : CommonSpec.absoluteCodeConversion.{u} :=
  CodingToL1.absoluteCode_of_squaredCode

theorem common : CommonSpec.commonStatement.{u} := by
  intro κ hκ hκlt B hB E hE Ω mΩ M length O L hcode
  obtain ⟨n₀, a, g, c, C, K, hc, hC, hK, hscale, herror⟩ :=
    CodingCommon.common κ hκ hκlt B hB E hE O L hcode
  refine ⟨n₀, a, g, c, C, K, hc, hC, hK, ?_, herror⟩
  intro n hn
  obtain ⟨hP, hlower, hupper, hmessage⟩ := hscale n hn
  have hlength : (1 : ℝ) ≤ ((length n : ℕ) : ℝ) := by
    exact_mod_cast (length n).property
  have hdecay :
      ((length n : ℕ) : ℝ) ^ (-24 : ℝ) ≤ ((length n : ℕ) : ℝ) ^ (-12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlength (by norm_num)
  exact ⟨hP, hlower, hupper,
    hmessage.trans (mul_le_mul_of_nonneg_left hdecay (by positivity)), hmessage⟩

theorem common_of_squaredCode : CommonSpec.commonOfSquaredCodeStatement.{u} := by
  intro κ B hB E hE Ω mΩ M length O L h
  have hcode := absoluteCode_of_squaredCode O L κ h
  exact common (min κ (1 / 2)) hcode.1 hcode.2.1 B hB E hE O L hcode

end ShiftLimits.Coding.Common
