import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ScaleOrders

namespace PC2D1.FND06.ScaleOrders
open PC2D1.FND05.SequenceTrees (Baire)
open ProjectiveScale
universe u v

/-- The refinement hypothesis is the comparison property of the successive
lexicographic truncations in the universal scale construction. -/
def Expected.scaleLimit : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (B : Set (X × Baire))
    (φ : ℕ → B → Ordinal.{v}) (s : ℕ ≃ List ℕ)
    (ψ ρ : ℕ → domain B → Ordinal.{u}),
    Enumeration s → IsScale B φ →
    (∀ i j, i ≤ j → ∀ p q, φ j p ≤ φ j q → φ i p ≤ φ i q) →
    Orders B φ s ψ → Paired B ψ ρ → IsScale (domain B) ρ

end PC2D1.FND06.ScaleOrders
