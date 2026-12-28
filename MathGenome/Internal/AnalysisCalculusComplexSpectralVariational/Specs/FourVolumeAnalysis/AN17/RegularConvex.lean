import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Convex
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_04
import Mathlib.Analysis.InnerProductSpace.Dual

namespace FourVolumeAnalysis.AN17.Specs

/-- The local tests may be restricted to any open neighborhood of the base point. -/
def regular_limiting_eq_convex : Prop :=
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ), Proper f → IsConvex f →
    ∀ x ∈ effectiveDomain f, ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U),
      x ∈ U →
      regularSubdiff U hU (toEReal ∘ f) x =
        {p | InnerProductSpace.toDual ℝ _ p ∈ subdifferential f x} ∧
      limitingSubdiff U hU (toEReal ∘ f) x =
        {p | InnerProductSpace.toDual ℝ _ p ∈ subdifferential f x}

end FourVolumeAnalysis.AN17.Specs
