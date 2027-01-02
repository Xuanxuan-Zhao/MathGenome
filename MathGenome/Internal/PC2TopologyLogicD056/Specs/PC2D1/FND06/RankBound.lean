import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_07
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_02

namespace PC2D1.FND06.RankBound
open Analytic
open scoped Ordinal
universe u v

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

def Comparisons (P : Set X) (r : X → Ordinal.{v}) : Prop :=
  ∃ W C S D : Set (X × X),
    standardAnalytic W ∧ standardCoanalytic C ∧ standardAnalytic S ∧ standardCoanalytic D ∧
    ∀ y ∈ P, ∀ x,
      ((x,y) ∈ W ↔ x ∈ P ∧ r x ≤ r y) ∧
      ((x,y) ∈ C ↔ x ∈ P ∧ r x ≤ r y) ∧
      ((x,y) ∈ S ↔ x ∈ P ∧ r x < r y) ∧
      ((x,y) ∈ D ↔ x ∈ P ∧ r x < r y)

/-- Order preservation and reflection, with no gaps below any attained value,
identify each normalized value with the order type of earlier attained values.
The normalized length is countable exactly when the image is countable. -/
def Expected.normalize : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Set Y) (r : Y → Ordinal.{v}), standardCoanalytic P → Comparisons P r →
    (∀ b : Ordinal.{v}, b < ω₁ →
      MeasurableSet {x | x ∈ P ∧ r x < b} ∧ MeasurableSet {x | x ∈ P ∧ r x ≤ b}) ∧
    ∃ n : Y → Ordinal.{u}, Comparisons P n ∧
      (∀ x ∈ P, ∀ y ∈ P, n x ≤ n y ↔ r x ≤ r y) ∧
      (∀ x ∈ P, ∀ b < n x, ∃ y ∈ P, n y = b) ∧
      (∀ x ∈ P, n x < ω₁) ∧
      (∀ A : Set Y, A ⊆ P → standardAnalytic A → ∃ b < ω₁, ∀ x ∈ A, n x < b) ∧
      (∀ b : Ordinal.{u}, b < ω₁ →
        MeasurableSet {x | x ∈ P ∧ n x < b} ∧ MeasurableSet {x | x ∈ P ∧ n x ≤ b}) ∧
      (MeasurableSet P ↔ (n '' P).Countable)

end PC2D1.FND06.RankBound
