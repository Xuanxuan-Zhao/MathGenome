import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.ProjectionDefinition

namespace IndexGeometry.AN10.C06.Spec
open Star.Spec Projections.Spec
universe u

def schroederBernstein : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), C05.Spec.isVonNeumann H M →
    ∀ p q, subequivalent H M p q → subequivalent H M q p → equivalent H M p q

end IndexGeometry.AN10.C06.Spec
