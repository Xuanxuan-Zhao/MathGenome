import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SobolevEmbed
import MathGenome.Internal.FourierSobolev.P102.U3.Plancherel
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
open MeasureTheory
open scoped FourierTransform
namespace FourVolumeAnalysis.AN04

private def invWeight (ξ : ℂ) : ℝ := (1 + ‖ξ‖ ^ 2)⁻¹

private theorem invWeight_mem : MemLp invWeight 2 volume := by
  have hc : Continuous invWeight := by
    unfold invWeight
    exact (continuous_const.add (continuous_norm.pow 2)).inv₀ (fun x => by change 1 + ‖x‖ ^ 2 ≠ (0 : ℝ); positivity)
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  have hi := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4)
    (by norm_num [Complex.finrank_real_complex])
  rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num] at hi
  simpa only [invWeight, Real.rpow_neg (show 0 ≤ 1 + ‖(_ : ℂ)‖ ^ 2 by positivity),
    Real.rpow_natCast, inv_pow] using hi

private theorem cancelWeight (u : PlaneL2) :
    invWeight • weightedFourier u = (planeFourier u : ℂ → ℂ) := by
  funext ξ
  have hn : (1 + ‖ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
  change invWeight ξ • (((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * planeFourier u ξ) = planeFourier u ξ
  rw [invWeight, Complex.real_smul, Complex.ofReal_inv,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hn)]

theorem sobolevEmbed :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PlaneL2, MemPlaneH2 u →
      ∃ v : ℂ → ℂ, Continuous v ∧ v =ᵐ[volume] u ∧
        ∀ z : ℂ, ‖v z‖ ≤ C * planeH2Norm u := by
  let K := (eLpNorm invWeight 2 volume).toReal
  refine ⟨K + 1, by unfold K; positivity, ?_⟩
  intro u hu
  unfold MemPlaneH2 at hu
  have hi : Integrable (planeFourier u : ℂ → ℂ) := by
    rw [← cancelWeight u, ← memLp_one_iff_integrable]
    exact invWeight_mem.smul hu
  have hbound := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    invWeight_mem.aestronglyMeasurable hu.aestronglyMeasurable
  rw [cancelWeight] at hbound
  have hb := ENNReal.toReal_mono
    (ENNReal.mul_ne_top invWeight_mem.eLpNorm_ne_top hu.eLpNorm_ne_top) hbound
  rw [ENNReal.toReal_mul, toReal_eLpNorm, lpNorm_one_eq_integral_norm hi.aestronglyMeasurable] at hb
  refine ⟨𝓕⁻ (planeFourier u : ℂ → ℂ), ?_, ?_, ?_⟩
  · have hc : Continuous (𝓕 (planeFourier u : ℂ → ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hi
    rw [show 𝓕⁻ (planeFourier u : ℂ → ℂ) = fun x => 𝓕 (planeFourier u : ℂ → ℂ) (-x)
      from funext (Real.fourierInv_eq_fourier_neg _)]
    exact hc.comp continuous_neg
  · have h := P102.U3.Plancherel.fourierInv_ae_integral (planeFourier u) hi
    rw [show 𝓕⁻ (planeFourier u) = u from planeFourier.symm_apply_apply u] at h
    exact h.symm
  · intro z
    rw [Real.fourierInv_eq_fourier_neg]
    refine (Real.norm_fourier_le_integral_norm _ _).trans (hb.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ENNReal.toReal_nonneg

end FourVolumeAnalysis.AN04
