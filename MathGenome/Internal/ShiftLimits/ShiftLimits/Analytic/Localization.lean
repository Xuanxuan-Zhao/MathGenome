import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.Localization
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Localization
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.KernelException

open MeasureTheory OrdinaryV89

namespace ShiftLimits.Analytic.Localization

open OrdinaryV89.KernelTransformSpec (factor transform)

noncomputable section

abbrev window := KernelTransformSpec.window
abbrev prefactor := KernelTransformSpec.factor
abbrev angularTransform := KernelTransformSpec.transform

theorem smoothWindow : LocalizationSpec.smoothWindowStatement :=
  KernelTransform.smoothWindow

theorem windowDerivativeBounds : LocalizationSpec.windowDerivativeBoundsStatement :=
  KernelTransform.windowBounds

theorem prefactorBound : LocalizationSpec.prefactorBoundStatement :=
  KernelTransform.factorBound

theorem angularTransformBounds : LocalizationSpec.angularTransformBoundsStatement :=
  KernelTransform.transformBounds

theorem absoluteConvergence : LocalizationSpec.absoluteConvergenceStatement :=
  OrdinaryV89.localization_absolute

theorem localizationIdentity : LocalizationSpec.localizationIdentityStatement :=
  OrdinaryV89.localization_identity

theorem cutoffOscillatoryIntegralBound : LocalizationSpec.cutoffOscillatoryIntegralBoundStatement :=
  KernelException.oscillatoryIntegralBound

theorem cutoffContributionBound : LocalizationSpec.cutoffContributionStatement := by
  intro Φ h hΦ hh J hJ
  obtain ⟨C, P₀, hC, hP₀, hbound⟩ := KernelException.cutoffContributionBound Φ h hΦ hh J hJ
  let scale : ℝ := 2 * Real.pi
  have hscale : 0 < scale := mul_pos (by norm_num) Real.pi_pos
  refine ⟨C / scale, P₀, div_pos hC hscale, hP₀, ?_⟩
  intro P hP q _ ψ w
  have hintegrand (t : ℝ) :
      transform Φ P t * Complex.exp (↑(-(t * Real.log P)) * Complex.I) *
          sexticCoefficient ψ (w + t) ⌊Real.log P⌋₊ * h (w + t) =
        transform Φ P t * h (w + t) * Complex.exp (↑(-(t * Real.log P)) * Complex.I) *
          sexticCoefficient ψ (w + t) ⌊Real.log P⌋₊ := by ring
  simp_rw [hintegrand]
  change ‖((factor P / scale : ℝ) : ℂ) * _‖ ≤ _
  rw [Complex.ofReal_div, div_mul_eq_mul_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hscale.le]
  calc
    _ ≤ (C * P / (1 + |w|) ^ J) / scale :=
      div_le_div_of_nonneg_right (hbound P hP ψ w) hscale.le
    _ = _ := by ring

end
end ShiftLimits.Analytic.Localization
