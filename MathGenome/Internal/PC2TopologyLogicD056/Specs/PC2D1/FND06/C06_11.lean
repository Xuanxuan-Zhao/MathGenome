import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.HurewiczScheme

namespace PC2D1.FND06.C06_11
open PC2D1.FND05.SequenceTrees Set
universe u

def Expected.hurewicz : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X),
    Analytic.analytic A → ¬ (∃ C : Set (Set X), C.Countable ∧ (∀ s ∈ C, IsClosed s) ∧ A = ⋃₀ C) →
    ∃ K : Set X, Nonempty (Cantor ≃ₜ K) ∧ (K \ A).Countable ∧
      K ⊆ closure (K \ A) ∧ Nonempty (Baire ≃ₜ ↥(K ∩ A)) ∧
      IsClosed ((Subtype.val : A → X) ⁻¹' K)
end PC2D1.FND06.C06_11
