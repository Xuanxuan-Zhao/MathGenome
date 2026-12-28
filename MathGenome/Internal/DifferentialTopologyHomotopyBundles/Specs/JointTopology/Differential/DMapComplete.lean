import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMapTopology
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.BoundaryInverse
import Mathlib.Topology.Metrizable.CompletelyMetrizable

namespace JointTopology.MapContracts
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.BoundaryInverseData
universe u

/-- Complete metrizability in the full compact-open smooth topology.
The global identity chart specifies the ordinary Euclidean smooth structure. -/
def euclideanCompleteType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M), IsBoundaryless S →
    ∀ (n : ℕ) (T : Manifold n .euclidean (Euclidean n)),
    euclideanChart n ∈ T.smoothStructure.val →
    @TopologicalSpace.IsCompletelyMetrizableSpace (SmoothMaps S T) (smoothTopology S T)

end JointTopology.MapContracts
