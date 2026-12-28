import Mathlib.Analysis.Convex.Basic
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.RestrictionContinuity

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Weak

open VariationalNotes.Existence.Specs

namespace Specs.FourVolumeAnalysis.AN17

/-- AN17-D02-05. Membership of the coercivity center witnesses nonemptiness. -/
def coerciveMonotoneVI : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    IsReflexive X → ∀
    (K : Set X), IsClosed K → Convex ℝ K → ∀ x₀ ∈ K,
    ∀ (A : X → X →L[ℝ] ℝ),
    (∀ u v : X, 0 ≤ (A v - A u) (v - u)) →
    (∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (A '' s)) →
    (∀ x y z : X, Continuous fun t : ℝ => A (x + t • y) z) →
    (∀ b : ℝ, ∃ r : ℝ, ∀ x ∈ K, r ≤ ‖x - x₀‖ → b ≤ A x (x - x₀) / ‖x - x₀‖) →
    ∀ ℓ : X →L[ℝ] ℝ, ∃ u ∈ K, (∀ v ∈ K, 0 ≤ (A u - ℓ) (v - u)) ∧
      ((∀ x ∈ K, ∀ y ∈ K, x ≠ y → 0 < (A x - A y) (x - y)) →
        ∀ w ∈ K, (∀ v ∈ K, 0 ≤ (A w - ℓ) (v - w)) → w = u)

end Specs.FourVolumeAnalysis.AN17
