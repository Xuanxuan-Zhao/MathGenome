import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DEscape

namespace JointTopology.Rays
open SmoothManifolds Set
universe u

/-- Regular parametrizations in a common smooth presentation of the manifold.
The ambient diffeomorphism transports all curves simultaneously. -/
def RegularFamily {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M) {P : Set M} (r : P → ℝ → M) : Prop :=
  ∃ E : Manifold m .euclidean M, ∃ f : M → M, IsDiffeomorphism E S f ∧
    ∃ g : P → ℝ → M, (∀ p, r p = f ∘ g p) ∧ ∀ p, Continuous (g p) ∧
      ∀ t : ℝ, ∀ c ∈ E.smoothStructure.val, g p t ∈ c.source →
        ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (c (g p s)).val) t ∧
        ∃ v, v ≠ 0 ∧ HasDerivAt (fun s => (c (g p s)).val) v t

/-- Rays start at zero. All separation and compactness conclusions hold
even after extending the parameter interval back to -1. -/
def raysType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold m a M), IsBoundaryless S → 2 ≤ m → ¬ IsCompact (univ : Set M) →
    ∀ P Q : Set M, Disjoint P Q → IsClosed (P ∪ Q) → IsDiscrete (P ∪ Q) →
    ∃ r : P → ℝ → M, RegularFamily S r ∧
      (∀ p, r p 0 = p.val) ∧
      (∀ p, Function.Injective (r p)) ∧
      (∀ p, Disjoint (range (r p)) Q) ∧
      Pairwise (fun p q => Disjoint (range (r p)) (range (r q))) ∧
      (∀ p K, IsCompact K → IsCompact (Ici (-1 : ℝ) ∩ r p ⁻¹' K)) ∧
      LocallyFinite (fun p => r p '' Ici (-1 : ℝ))

end JointTopology.Rays
