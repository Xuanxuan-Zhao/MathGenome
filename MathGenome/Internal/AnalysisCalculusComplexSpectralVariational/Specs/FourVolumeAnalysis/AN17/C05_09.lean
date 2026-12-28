import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Splitting
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_05

namespace FourVolumeAnalysis.AN17.Splitting.Expected
universe u

/-- The real sphere infimum in the strict gap is finite. Boundedness below
excludes the default real infimum of an unbounded set. -/
def cylinderLinking : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y Z : Submodule ℝ X) [FiniteDimensional ℝ Y], Y.IsTopCompl Z →
    ∀ (e : Z), ‖e‖ = 1 → ∀ (r R : ℝ), 0 < r → r < R →
    (∀ γ : admissible (plane Y e) (Q Y e R),
      ∃ q : Q Y e R, ∃ z ∈ S Z r, γ.val q = (z : X)) ∧
    ∀ (J : X → ℝ) (hJ : ContDiff ℝ 1 J),
      let B := boundary (plane Y e) (Q Y e R)
      let g := inclusion (plane Y e) (Q Y e R)
      let energy := fun z : S Z r => J (z.val : X)
      let c := minimaxLevel J B g
      BddBelow (Set.range energy) → (⨆ b : B, J (g b)) < (⨅ z, energy z) →
      (⨅ z, energy z) ≤ c ∧ (PalaisSmaleAt J hJ c → IsCriticalValue J hJ c)

end FourVolumeAnalysis.AN17.Splitting.Expected
