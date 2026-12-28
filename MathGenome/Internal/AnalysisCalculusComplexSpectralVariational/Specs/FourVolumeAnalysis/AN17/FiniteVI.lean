import Mathlib.Analysis.Convex.Basic
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.RestrictionContinuity

namespace Specs.FourVolumeAnalysis.AN17

/-- The finite test step of 7.5 works before using reflexivity or completeness. -/
def finiteVI : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X), IsClosed K → Convex ℝ K → ∀ x₀ ∈ K,
    ∀ (A : X → X →L[ℝ] ℝ),
    (∀ u v : X, 0 ≤ (A v - A u) (v - u)) →
    (∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (A '' s)) →
    (∀ x y z : X, Continuous fun t : ℝ => A (x + t • y) z) →
    (∀ b : ℝ, ∃ r : ℝ, ∀ x ∈ K, r ≤ ‖x - x₀‖ → b ≤ A x (x - x₀) / ‖x - x₀‖) →
    ∀ ℓ : X →L[ℝ] ℝ, ∃ R : ℝ, 0 < R ∧
      (∀ x ∈ K, R ≤ ‖x - x₀‖ → 0 < (A x - ℓ) (x - x₀)) ∧
      ∀ S : Set X, S.Finite → S ⊆ K → ∃ u ∈ K, ‖u - x₀‖ < R ∧
        ∀ v ∈ S, 0 ≤ (A u - ℓ) (v - u)

end Specs.FourVolumeAnalysis.AN17
