import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Tickets

namespace PC2D1.FND06.D02_07
open MeasureTheory
universe u

def Hyperfinite {X : Type u} [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∃ F : ℕ → Setoid X, Monotone F ∧
    (∀ n, MeasurableSet {p : X × X | (F n).r p.1 p.2}) ∧
    (∀ n x, {y | (F n).r x y}.Finite) ∧ ∀ x y, E.r x y ↔ ∃ n, (F n).r x y

def Expected.modNull : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (E : Setoid X),
    MeasurableSet {p : X × X | E.r p.1 p.2} →
    (∀ x, {y | E.r x y}.Countable) →
    ((∃ A : Set X, MeasurableSet A ∧ μ A = 1 ∧
      ∃ p : ℕ → A → A → ℝ, Tickets.Reiter (fun x y : A => E.r x.val y.val) p) ↔
    ∃ B : Set X, MeasurableSet B ∧ μ B = 1 ∧
      Hyperfinite (Setoid.comap (fun x : B => x.val) E))

end PC2D1.FND06.D02_07
