import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.OddPair
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.EvenPair

namespace IndexGeometry.AN10.D04.Pairing.Spec
universe u v

/-- Theorem 10.3. The odd formula uses the ordinary unitary picture of
relative K₁ and the even formula uses the unital identification of the
rank kernel with G(V(B)). Both formulas include Fredholmness on the
compressed spaces. The group laws used in the odd formula exist. -/
def pairing : Prop :=
  OddPair.Spec.pairing.{u,v} ∧ EvenPair.Spec.pairing.{u,v} ∧
    StableOperations.Spec.unitaryGroup.{v}

end IndexGeometry.AN10.D04.Pairing.Spec
