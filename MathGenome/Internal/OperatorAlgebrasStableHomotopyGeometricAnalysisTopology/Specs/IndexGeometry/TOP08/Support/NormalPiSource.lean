import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.NormalPi

namespace IndexGeometry.TOP08.NormalPiSpec
open NormalSpec NormalMapSpec PDSpec

def sourceType : Prop :=
  ∀ {X : TopCat.{0}} {Y : Set X} {n : ℕ} {z : H Y n}
    {ξ : Oriented X} {x : X} (B : Based z ξ x),
    Group.IsFinitelyPresented (fundamental B)

end IndexGeometry.TOP08.NormalPiSpec
