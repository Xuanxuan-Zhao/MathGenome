import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star

namespace IndexGeometry.AN10.Irreducible.Spec
open IndexGeometry.AN10.Star.Spec
universe u v

def scalarCommutant : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : Representation A H),
    Irreducible A H π ↔ ∀ T ∈ commutant H (Set.range π), ∃ z : ℂ, T = z • (1 : H →L[ℂ] H)

def positiveContractions : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : Representation A H),
    Irreducible A H π ↔ ∀ T ∈ commutant H (Set.range π),
      Positive (H →L[ℂ] H) T → ‖T‖ ≤ 1 → ∃ z : ℂ, T = z • (1 : H →L[ℂ] H)

def orderInterval : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : Representation A H),
    Irreducible A H π ↔ ∀ T ∈ commutant H (Set.range π),
      Positive (H →L[ℂ] H) T → orderRelation (H →L[ℂ] H) T 1 →
      ∃ z : ℂ, T = z • (1 : H →L[ℂ] H)

end IndexGeometry.AN10.Irreducible.Spec
