import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_07

namespace PC2D1.FND06.D03_08
open FND05 Presented D03_07
universe u v

def remaining (n : ℕ) (_ : Unit) (k : ℕ) := k = 0 ∨ n + 1 ≤ k
def selected (n : ℕ) (_ : Unit) (k : ℕ) := k = n + 1

def test (R : ℕ → Unit → ℕ → Prop) : Lightface.Relation 1 2 :=
  fun a x => R (a 0) () (x 1 0)

namespace Expected
def countableSections : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (z : Lightface.Base) (D : Data X) (E : Data Y), FastCodes.Available z E →
    ∀ P : X → Y → Prop, DeltaPair z D E P → (∀ x, {y | P x y}.Countable) →
      Delta11 z D {x | ∃ y, P x y} ∧ Uniformizable z D E P

def deletion : Prop :=
  ∃ (D : Data Unit) (E : Data ℕ),
    D.centers = (fun _ => ()) ∧ E.centers = id ∧
    (∀ i j, @dist Unit D.metric.toDist i j = 0) ∧
    (∀ i j, @dist ℕ E.metric.toDist i j = if i = j then 0 else 1) ∧
    (∀ k, canonical E k 0 = k) ∧
    (∀ z, Recursive z D ∧ Recursive z E ∧
      (∀ R ∈ ({remaining, selected} : Set (ℕ → Unit → ℕ → Prop)),
        Lightface.RecursiveTest z (test R) ∧ Lightface.Delta11 z (test R) ∧
        ∀ n, DeltaPair z D E (R n)) ∧
      ∀ n, Delta11 z D {x | ∃ k, remaining n x k}) ∧
    (∀ n x, {k | remaining n x k}.Countable ∧ (∃ k, remaining n x k) ∧
      (∃! k, selected n x k) ∧
      ∀ k, selected n x k → remaining n x k ∧ 0 < k ∧
        ∀ j, remaining n x j → 0 < j → k ≤ j) ∧
    (∀ x k, remaining 0 x k) ∧
    (∀ n x k, remaining (n+1) x k ↔ remaining n x k ∧ ¬ selected n x k) ∧
    (⋂ n, {p : Unit × ℕ | remaining n p.1 p.2}) = {((), 0)}
end Expected
end PC2D1.FND06.D03_08
