import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Spaces
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

namespace IndexGeometry.TOP05.JamesLoopModelSpec

def result : Prop :=
  ∀ (r : ℕ), 1 ≤ r →
    let a := (Spaces.sphere (r+1+1)).point
    let M := Spaces.mappingSpace (Spaces.sphere 2) (Spaces.sphere (r+1+1))
    ∃ f : C(Path (Path.refl a) (Path.refl a), M),
      f (Path.refl (Path.refl a)) = M.point ∧
      KTheoryFoundations.TopologyModelSpec.IsWeakEquivalence f

end IndexGeometry.TOP05.JamesLoopModelSpec
