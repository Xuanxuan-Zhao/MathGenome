import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TreeOrder

namespace PC2D1.FND06.C02_05b.Expected
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic Set
open scoped PC2D1.FND06.TreeOrder
universe u

def reduction : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (P : ℕ → Set X), (∀ i, standardCoanalytic (P i)) →
    ∃ Q : ℕ → Set X, (∀ i, standardCoanalytic (Q i)) ∧
      (∀ i, Q i ⊆ P i) ∧ Pairwise (fun i j => Disjoint (Q i) (Q j)) ∧
      (⋃ i, Q i) = ⋃ i, P i ∧
      ∀ i x, x ∈ P i → (∀ j, x ∈ P j → j = i) → x ∈ Q i

def inseparable : Prop :=
  ∃ P Q : Set Cantor, coanalytic P ∧ coanalytic Q ∧ Disjoint P Q ∧
    ¬ ∃ B : Set Cantor, @MeasurableSet Cantor (borel Cantor) B ∧ P ⊆ B ∧ Disjoint B Q

end PC2D1.FND06.C02_05b.Expected
