import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.TagSteps

open Set MeasureTheory SingleVariableAnalysis.Riemann

namespace Specs.FourVolumes.AN01

def continuousTaggedStieltjes : Prop :=
  ∀ {a b : ℝ} (h : a < b) (F : ℝ → ℝ), BVValue F a b → RightContinuousOnValue F a b →
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) →
    let μ := dFValue F a b
    let I := ∫ᵛ x, f x ∂•μ
    let ω := fun r : ℝ => sSup {z : ℝ | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b,
      |x - y| ≤ r ∧ z = |f x - f y|}
    Integrable f μ.totalVariation ∧
    (∀ (P : Partition a b) (t : Tagging P),
      |D02_10.sumValue h P t f F - I| ≤ ω (mesh P) * (μ.totalVariation (Ioc a b)).toReal ∧
      ω (mesh P) * (μ.totalVariation (Ioc a b)).toReal =
        ω (mesh P) * (variationValue F a b).toReal) ∧
    (∀ J, D02_10.meshValue h f F J ↔ J = I) ∧
    (∀ J, D02_10.refinementValue h f F J ↔ J = I)

end Specs.FourVolumes.AN01
