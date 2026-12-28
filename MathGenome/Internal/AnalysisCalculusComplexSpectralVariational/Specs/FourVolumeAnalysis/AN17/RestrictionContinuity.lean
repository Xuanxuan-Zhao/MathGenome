import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Specs.FourVolumeAnalysis.AN17

def restrictionContinuity : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X → X →L[ℝ] ℝ),
    (∀ u v : X, 0 ≤ (A v - A u) (v - u)) →
    (∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (A '' s)) →
    (∀ x y z : X, Continuous fun t : ℝ => A (x + t • y) z) →
    ∀ (ℓ : X →L[ℝ] ℝ) (L : Submodule ℝ X) [FiniteDimensional ℝ L],
      Continuous fun x : X => (A x - ℓ).domRestrict L

end Specs.FourVolumeAnalysis.AN17
