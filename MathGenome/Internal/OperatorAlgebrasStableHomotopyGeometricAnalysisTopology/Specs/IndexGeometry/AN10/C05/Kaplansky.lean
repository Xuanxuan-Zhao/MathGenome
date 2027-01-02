import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Topologies

namespace IndexGeometry.AN10.C05.Spec
open IndexGeometry.AN10.Star.Spec
universe u

def contractionDensity {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Set (Operator H)) : Prop :=
  ∀ T ∈ Set.centralizer (Set.centralizer A), ‖T‖ ≤ 1 →
    (Positive (Operator H) T →
      T ∈ @closure _ (sot H) {S | S ∈ A ∧ Positive (Operator H) S ∧ ‖S‖ ≤ 1}) ∧
    (IsSelfAdjoint T →
      T ∈ @closure _ (sot H) {S | S ∈ A ∧ IsSelfAdjoint S ∧ ‖S‖ ≤ 1}) ∧
    T ∈ @closure _ (strongStar H) {S | S ∈ A ∧ ‖S‖ ≤ 1}

def kaplansky : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (∀ A : StarSubalgebra ℂ (Operator H), IsClosed (A : Set (Operator H)) →
      contractionDensity (A : Set (Operator H))) ∧
    (∀ A : NonUnitalStarSubalgebra ℂ (Operator H), IsClosed (A : Set (Operator H)) →
      Dense (Submodule.span ℂ {y : H | ∃ (a : Operator H), a ∈ A ∧ ∃ x : H, a x = y} : Set H) →
      contractionDensity (A : Set (Operator H)))

end IndexGeometry.AN10.C05.Spec
