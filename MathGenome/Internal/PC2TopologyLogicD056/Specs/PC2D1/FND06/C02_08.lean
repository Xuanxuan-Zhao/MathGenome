import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RankBound
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RankMaps

namespace PC2D1.FND06.C02_08
open FND05.SequenceTrees Analytic RankMaps RankBound
open scoped Ordinal
universe u v

def BorelFamily {X : Type u} [MeasurableSpace X] (T : X → Rooted) : Prop :=
  ∀ s, MeasurableSet {x | s ∈ (T x).val.val}

namespace Expected
def coding : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (S T : X → Rooted),
    BorelFamily S → BorelFamily T →
    standardAnalytic {x | Weak (S x) (T x)} ∧ standardAnalytic {x | Strict (S x) (T x)}

def cutoff : Prop :=
  ∀ b : Ordinal.{0}, b < ω₁ → ∃ T : Rooted, ¬ (body T.val).Nonempty ∧ rootRank T = b ∧
    ∀ S : Rooted, (Weak S T ↔ ¬ (body S.val).Nonempty ∧ rootRank S ≤ b) ∧
      (Strict S T ↔ ¬ (body S.val).Nonempty ∧ rootRank S < b)

def ranks : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (P : Set X),
    standardCoanalytic P → ∃ T : X → Rooted, BorelFamily T ∧
      (∀ x, x ∈ P ↔ ¬ (body (T x).val).Nonempty) ∧
      let r := fun x => rootRank (T x)
      Comparisons P r ∧ (∀ x ∈ P, r x < ω₁) ∧
      (∀ b : Ordinal.{0}, b < ω₁ →
        MeasurableSet {x | x ∈ P ∧ r x < b} ∧ MeasurableSet {x | x ∈ P ∧ r x ≤ b}) ∧
      (∀ A : Set X, A ⊆ P → standardAnalytic A → ∃ b < ω₁, ∀ x ∈ A, r x < b) ∧
      ∃ n : X → Ordinal.{u}, Comparisons P n ∧
        (∀ x ∈ P, ∀ y ∈ P, n x ≤ n y ↔ r x ≤ r y) ∧
        (∀ x ∈ P, ∀ b < n x, ∃ y ∈ P, n y = b) ∧
        (∀ x ∈ P, n x < ω₁) ∧
        (∀ A : Set X, A ⊆ P → standardAnalytic A → ∃ b < ω₁, ∀ x ∈ A, n x < b) ∧
        (∀ b : Ordinal.{u}, b < ω₁ →
          MeasurableSet {x | x ∈ P ∧ n x < b} ∧ MeasurableSet {x | x ∈ P ∧ n x ≤ b}) ∧
        (MeasurableSet P ↔ (n '' P).Countable)

def normalize : Prop := RankBound.Expected.normalize.{u,v}
end Expected
end PC2D1.FND06.C02_08
