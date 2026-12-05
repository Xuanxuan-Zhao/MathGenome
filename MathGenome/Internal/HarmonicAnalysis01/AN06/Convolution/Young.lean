import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Definitions
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Distributions.YoungConvolutionInequality

open MeasureTheory
open scoped ENNReal
open AN06.Fourier (Euclidean)

namespace AN06.Convolution

open ExpandedFA.Distributions.ConvolutionEndpointBoundsSpec (ConvolutionValue)

/-- Young's convolution inequality on Euclidean space for arbitrary Lebesgue
representatives and all admissible exponents. -/
theorem young {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (_hd : 0 < d)
    (p q r : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hrel : 1 + r⁻¹ = p⁻¹ + q⁻¹) (f g : Euclidean d → 𝕜)
    (hf : MemLp f p volume) (hg : MemLp g q volume) :
    (∀ᵐ x ∂volume, convolutionExistsAt f g x) ∧
      MemLp (convolution f g) r volume ∧
      eLpNorm (convolution f g) r volume ≤ eLpNorm f p volume * eLpNorm g q volume := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp _
  obtain ⟨hexists, _, hmem, hbound⟩ :=
    ExpandedFA.Distributions.young_convolution p q r hp hq hr hrel (f ∘ e) (g ∘ e)
      (hf.comp_measurePreserving he) (hg.comp_measurePreserving he)
  -- The coordinate equivalence preserves subtraction and Lebesgue measure.
  have hconv : ConvolutionValue (f ∘ e) (g ∘ e) = convolution f g ∘ e := by
    funext x
    exact he.integral_comp' (fun y => f y * g (e x - y))
  have hcoord : ∀ᵐ x ∂volume, convolutionExistsAt f g (e x) := by
    filter_upwards [hexists] with x hx
    exact (he.integrable_comp_emb e.measurableEmbedding).mp hx
  rw [hconv] at hmem hbound
  have hmem' := hmem.comp_measurePreserving he.symm
  rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id] at hmem'
  refine ⟨?_, hmem', ?_⟩
  · have h := he.symm.quasiMeasurePreserving.ae hcoord
    simpa only [MeasurableEquiv.apply_symm_apply] using h
  · simpa only [eLpNorm_comp_measurePreserving hmem'.aestronglyMeasurable he,
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable he,
      eLpNorm_comp_measurePreserving hg.aestronglyMeasurable he] using hbound

/-- When the output exponent is infinite, Hölder bounds the absolute
convolution integral at each point. -/
theorem young_top {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (_hd : 0 < d)
    (p q : ℝ≥0∞) (_hp : 1 ≤ p) (_hq : 1 ≤ q) (hrel : p⁻¹ + q⁻¹ = 1)
    (f g : Euclidean d → 𝕜) (hf : MemLp f p volume) (hg : MemLp g q volume)
    (x : Euclidean d) :
    convolutionExistsAt f g x ∧
      ‖convolution f g x‖ₑ ≤ (∫⁻ y, ‖f y * g (x - y)‖ₑ ∂volume) ∧
      (∫⁻ y, ‖f y * g (x - y)‖ₑ ∂volume) ≤ eLpNorm f p volume * eLpNorm g q volume := by
  have : p.HolderConjugate q := ENNReal.holderConjugate_iff.mpr hrel
  have hsub := (volume : Measure (Euclidean d)).measurePreserving_sub_left x
  have htranslate := hg.comp_measurePreserving hsub
  refine ⟨hf.integrable_mul htranslate, enorm_integral_le_lintegral_enorm _, ?_⟩
  calc
    (∫⁻ y, ‖f y * g (x - y)‖ₑ ∂volume)
      ≤ eLpNorm (fun y => f y * g (x - y)) 1 volume := lintegral_enorm_le_eLpNorm_one
    _ ≤ eLpNorm f p volume * eLpNorm (g ∘ fun y => x - y) q volume :=
      eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable htranslate.aestronglyMeasurable
    _ = eLpNorm f p volume * eLpNorm g q volume := by
      rw [eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hsub]

end AN06.Convolution
