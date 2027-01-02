import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_08

namespace PC2D1.FND06.DisjointReduction
open Analytic RankBound Set
open scoped Ordinal
universe u

/-- At equal rank the smaller index wins. -/
def Expected.reduce : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (P : ℕ → Set X), (∀ i, standardCoanalytic (P i)) →
    ∃ Q : ℕ → Set X, (∀ i, standardCoanalytic (Q i)) ∧
      (∀ i, Q i ⊆ P i) ∧ Pairwise (fun i j => Disjoint (Q i) (Q j)) ∧
      (⋃ i, Q i) = ⋃ i, P i ∧
      (∀ i x, x ∈ P i → (∀ j, x ∈ P j → j = i) → x ∈ Q i) ∧
      ∃ r : X × ℕ → Ordinal.{0},
        Comparisons {p | p.1 ∈ P p.2} r ∧
        (∀ i x, x ∈ P i → r (x,i) < ω₁) ∧
        ∀ i x, x ∈ Q i ↔ x ∈ P i ∧ ∀ j, x ∈ P j →
          if j < i then r (x,i) < r (x,j) else r (x,i) ≤ r (x,j)

end PC2D1.FND06.DisjointReduction
