import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Topologies

namespace IndexGeometry.AN10.C05.Spec
open IndexGeometry.AN10.Star.Spec
universe u

def doubleCommutant : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : StarSubalgebra ℂ (Operator H)),
    Set.centralizer (Set.centralizer (A : Set (Operator H))) =
      @closure _ (sot H) (A : Set (Operator H)) ∧
    @closure _ (sot H) (A : Set (Operator H)) =
      @closure _ (wot H) (A : Set (Operator H))

def commutantVonNeumann : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : Set (Operator H)), (∀ T ∈ s, star T ∈ s) →
    ∃ M : StarSubalgebra ℂ (Operator H),
      (M : Set (Operator H)) = Set.centralizer s ∧ isVonNeumann H M

def vonNeumannIffBicommutant : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : StarSubalgebra ℂ (Operator H)),
    isVonNeumann H A ↔
      (A : Set (Operator H)) = Set.centralizer (Set.centralizer (A : Set (Operator H)))

end IndexGeometry.AN10.C05.Spec
