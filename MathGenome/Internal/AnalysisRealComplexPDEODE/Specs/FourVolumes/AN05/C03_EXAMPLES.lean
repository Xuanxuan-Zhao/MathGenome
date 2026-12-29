import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ConvexHull

namespace FourVolumes.AN05.Expected

def convexExample : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)}, IsDomain D → Convex ℝ D → IsHolomorphicallyConvex D

def shellExample : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (a : Cn n) {r R : ℝ}, 0 ≤ r → r < R →
    let B := euclideanBall a R
    let S := B \ euclideanClosedBall a r
    IsDomain S ∧
    (∀ f : Cn n → ℂ, HolomorphicOn f S →
      ∃ F : Cn n → ℂ, HolomorphicOn F B ∧ Set.EqOn F f S) ∧
    ¬ IsDomainOfHolomorphy S

end FourVolumes.AN05.Expected
