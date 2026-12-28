import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth

namespace JointTopology.Contracts
open SmoothManifolds Set
universe u

/-- TOP02-5.8. Erasing a closed discrete set. -/
def eraseDiscreteType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold m a M), IsBoundaryless S → 2 ≤ m → ¬ IsCompact (univ : Set M) →
    ∀ P Q : Set M, Disjoint P Q → IsClosed (P ∪ Q) → IsDiscrete (P ∪ Q) →
    ∃ φ : M → M, IsSmoothEmbedding S S φ ∧ IsOpen (range φ) ∧
      (∀ p ∈ P, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ Disjoint U (range φ)) ∧ Q ⊆ range φ

end JointTopology.Contracts
