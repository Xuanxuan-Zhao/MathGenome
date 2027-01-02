import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Bicommutant

namespace IndexGeometry.AN10.KaplanskySelf.Spec
open IndexGeometry.AN10.Star.Spec IndexGeometry.AN10.C05.Spec
universe u

def selfAdjoint : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : StarSubalgebra ℂ (Operator H)), IsClosed (A : Set (Operator H)) →
    ∀ T ∈ Set.centralizer (Set.centralizer (A : Set (Operator H))),
      IsSelfAdjoint T → ‖T‖ ≤ 1 →
      T ∈ @closure _ (sot H) {S : Operator H | S ∈ A ∧ IsSelfAdjoint S ∧ ‖S‖ ≤ 1}

def positive : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : StarSubalgebra ℂ (Operator H)), IsClosed (A : Set (Operator H)) →
    ∀ T ∈ Set.centralizer (Set.centralizer (A : Set (Operator H))),
      Positive (Operator H) T → ‖T‖ ≤ 1 →
      T ∈ @closure _ (sot H) {S : Operator H | S ∈ A ∧ Positive (Operator H) S ∧ ‖S‖ ≤ 1}

end IndexGeometry.AN10.KaplanskySelf.Spec
