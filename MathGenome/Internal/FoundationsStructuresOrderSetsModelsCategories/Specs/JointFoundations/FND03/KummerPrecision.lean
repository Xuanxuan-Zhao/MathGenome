import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Values
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Order.Interval.Finset.Nat

namespace JointFoundations.FND03.Valued
universe u

/-- D06.3 and precision for principal units. The chosen constant may lie
in the ambient field itself. The threshold is expressed without division
in the ordered group. -/
def Laws.kummerPrecision : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] (A : ValuationSubring F)
    (p : ℕ) (_ : p.Prime) [CharP (Residue A) p] (_ : Henselian A)
    (c : F) (_ : c ^ (p-1) = -(p : F)),
    let l := value A (p : F)
    let t := value A (c ^ p)
    let a := fun j : ℕ => (p.choose j : F) * c ^ j / c ^ p
    (0 < l ∧ (p-1) • t = p • l ∧ t ≤ l + l) ∧
    (∀ j ∈ Finset.Ico 2 p, 0 < value A (a j)) ∧
    (∀ b y : F, (1+c*y)^p = 1+b ↔
      y^p-y + ∑ j ∈ Finset.Ico 2 p, a j * y^j = b / c^p) ∧
    (∀ b : F, t < value A b → ∃ z : F, z ≠ 0 ∧ z^p = 1+b) ∧
    (∀ x y : F, 0 < value A x → 0 < value A y → t < value A (x-y) →
      ∃ z : F, z ≠ 0 ∧ 1+x = z^p * (1+y)) ∧
    (∀ u B : F, l < value A (u^p) → l < value A B →
      l < value A (-(p : F)*u) ∧
      value A (-(p : F)*u) = l + value A u ∧
      t < value A ((1+u)^p - (1+u^p+(p : F)*u)) ∧
      t < value A ((1+B+u^p) - (1+u)^p * (1+B-(p : F)*u)) ∧
      ∃ z : F, z ≠ 0 ∧ 1+B+u^p = z^p * (1+B-(p : F)*u))

end JointFoundations.FND03.Valued
