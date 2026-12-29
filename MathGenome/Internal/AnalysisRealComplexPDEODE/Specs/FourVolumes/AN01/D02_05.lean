import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.TagSteps

open Set MeasureTheory

namespace Specs.FourVolumes.AN01.D02_05

def meshLimit : Prop :=
  ∀ {a b : ℝ} (h : a < b) (F f : ℝ → ℝ), BVValue F a b →
    RightContinuousOnValue F a b →
    (∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) →
    Measurable ((Icc a b).domRestrict f) →
    (∀ᵐ x ∂(dFValue F a b).totalVariation, ContinuousWithinAt f (Icc a b) x) →
    D02_10.meshValue h f F (∫ᵛ x, f x ∂•(dFValue F a b))

end Specs.FourVolumes.AN01.D02_05
