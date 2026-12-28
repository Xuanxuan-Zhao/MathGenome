import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Splitting

namespace FourVolumeAnalysis.AN17.Splitting.Expected
universe u

def cylinderIntersection : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y Z : Submodule ℝ X) [FiniteDimensional ℝ Y], Y.IsTopCompl Z →
    ∀ (e : Z), ‖e‖ = 1 → ∀ (r R : ℝ), 0 < r → r < R →
    ∀ γ : admissible (plane Y e) (Q Y e R),
      ∃ q : Q Y e R, ∃ z ∈ S Z r, γ.val q = (z : X)

end FourVolumeAnalysis.AN17.Splitting.Expected
