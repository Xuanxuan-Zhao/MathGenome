import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SMarking

namespace JointTopology.Marking.Contracts
open SmoothManifolds
universe u

/-- The converse implication in TOP02-7.2. Closedness need only be
specified in the starting structure. -/
def heightPushforwardType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (A B : Manifold n a X), IsClosedManifold A →
    HasIsotopicDiffeomorphism A B → SmoothHeightConcordant A B

end JointTopology.Marking.Contracts
