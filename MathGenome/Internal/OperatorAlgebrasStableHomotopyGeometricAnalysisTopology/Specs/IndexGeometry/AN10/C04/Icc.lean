import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DiscreteTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Projections

namespace IndexGeometry.AN10.C04.Icc.Spec
open DiscreteTrace.Spec
universe u

def icc : Prop := ∀ (G : Type u) [Group G],
  conclusion G ∧
  (Nontrivial G → (Projections.Spec.isFactor (H G) (algebra G) ↔
    ∀ s : G, s ≠ 1 → (Set.range fun t : G => t * s * t⁻¹).Infinite)) ∧
  (Subsingleton G → (algebra G : Set (B G)) = Set.range (fun c : ℂ => c • (1 : B G)))

end IndexGeometry.AN10.C04.Icc.Spec
