import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.BoundaryInverse

namespace JointTopology.Contracts
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.BoundaryInverseData Set
universe u

/-- The immersion assertion of TOP02-5.9, with the standard Euclidean target. -/
def openImmerseType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold m a M), IsBoundaryless S → 2 ≤ m → ¬ IsCompact (univ : Set M) →
    ∃ T : Manifold (2*m-1) .euclidean (Euclidean (2*m-1)),
      euclideanChart _ ∈ T.smoothStructure.val ∧
      ∃ f : M → Euclidean (2*m-1), IsSmoothImmersion S T f

end JointTopology.Contracts
