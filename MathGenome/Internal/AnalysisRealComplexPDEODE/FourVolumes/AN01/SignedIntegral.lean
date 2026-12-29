import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.SignedData
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.SignedIntegral

open MeasureTheory

namespace FourVolumes.AN01

private theorem positiveIntegral (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℝ) :
    (∫ᵛ x, f x ∂•μ.toSignedMeasure) = ∫ x, f x ∂μ := by
  have h : (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)) =
      (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip := by
    refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
    exact mul_comm x y
  rw [h, VectorMeasure.integral_toSignedMeasure]

theorem signedIntegral_eq (ν : SignedMeasure ℝ) (f : ℝ → ℝ)
    (hf : Integrable f ν.totalVariation) :
    (∫ᵛ x, f x ∂•ν) = (∫ x, f x ∂ν.toJordanDecomposition.posPart) -
      ∫ x, f x ∂ν.toJordanDecomposition.negPart := by
  unfold SignedMeasure.totalVariation at hf
  have hp : ν.toJordanDecomposition.posPart.toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact hf.left_of_add_measure
  have hn : ν.toJordanDecomposition.negPart.toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact hf.right_of_add_measure
  conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition ν,
    JordanDecomposition.toSignedMeasure]
  rw [VectorMeasure.integral_sub_vectorMeasure hp hn, positiveIntegral, positiveIntegral]

theorem abs_signedIntegral_le (ν : SignedMeasure ℝ) (f : ℝ → ℝ)
    (hf : Integrable f ν.totalVariation) :
    |∫ᵛ x, f x ∂•ν| ≤ ∫ x, |f x| ∂ν.totalVariation := by
  rw [signedIntegral_eq ν f hf]
  unfold SignedMeasure.totalVariation at hf ⊢
  rw [integral_add_measure hf.left_of_add_measure.abs hf.right_of_add_measure.abs]
  exact (abs_sub _ _).trans (add_le_add (abs_integral_le_integral_abs)
    (abs_integral_le_integral_abs))

theorem signedIntegral_indicator (ν : SignedMeasure ℝ) (f : ℝ → ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) :
    (∫ᵛ x, s.indicator f x ∂•ν) = ∫ᵛ x, f x ∂•(ν.restrict s) := by
  rw [VectorMeasure.integral_indicator hs]

theorem signedSetIntegral_eq (ν : SignedMeasure ℝ) (f : ℝ → ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) (hf : IntegrableOn f s ν.totalVariation) :
    (∫ᵛ x in s, f x ∂•ν) = (∫ x in s, f x ∂ν.toJordanDecomposition.posPart) -
      ∫ x in s, f x ∂ν.toJordanDecomposition.negPart := by
  rw [← signedIntegral_indicator ν f s hs, signedIntegral_eq ν _ ((integrable_indicator_iff hs).2 hf),
    integral_indicator hs, integral_indicator hs]

end FourVolumes.AN01
