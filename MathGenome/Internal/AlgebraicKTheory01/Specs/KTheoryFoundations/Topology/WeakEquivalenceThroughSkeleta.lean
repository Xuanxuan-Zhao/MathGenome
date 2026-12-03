import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

namespace KTheoryFoundations.TopologyModelSpec

universe u v

/-- Weak equivalences on increasing subspaces pass to the full map when every
compact subset of each space is contained in one of its stages. -/
def weakEquivalenceThroughSkeleta : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (U : ℕ → Set X) (V : ℕ → Set Y) (f : C(X, Y)),
    Monotone U → Monotone V →
    (∀ K : Set X, IsCompact K → ∃ n, K ⊆ U n) →
    (∀ K : Set Y, IsCompact K → ∃ n, K ⊆ V n) →
    ∀ hf : ∀ n, Set.MapsTo f (U n) (V n),
      (∀ n, IsWeakEquivalence
        (⟨fun x : U n ↦ ⟨f x, hf n x.property⟩,
          (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(U n, V n))) →
      IsWeakEquivalence f

end KTheoryFoundations.TopologyModelSpec
