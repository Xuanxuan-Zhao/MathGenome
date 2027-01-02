import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FramePath
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StableData

namespace IndexGeometry.AN10.D01.Frame.Spec
open StableData.Spec
universe u v

def ChangingFrame : Prop :=
  FramePath.Spec.LocalFrame.{u,v} ∧ FramePath.Spec.Single.{u,v} ∧
  ∀ (C : Type u) [CStarAlgebra C] (x y : Projections C),
    StableEquivalent C x y ↔ StableProjectionPath C x y

end IndexGeometry.AN10.D01.Frame.Spec
