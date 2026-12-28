import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SMarking

namespace JointTopology.Marking.Contracts
open SmoothManifolds
universe u

/-- TOP02-7.2 on the fixed marked closed space X. -/
def concordanceType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (A B : Manifold n a X), IsClosedManifold A →
    (SmoothHeightConcordant A B ↔ HasIsotopicDiffeomorphism A B)

end JointTopology.Marking.Contracts
