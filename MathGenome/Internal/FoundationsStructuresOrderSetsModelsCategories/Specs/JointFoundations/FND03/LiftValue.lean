import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Values
import Mathlib.Algebra.Field.Subfield.Basic

namespace JointFoundations.FND03.Valued
universe u v

def Laws.liftValue : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L]
    (A : ValuationSubring K) (B : ValuationSubring L)
    [CharZero (Residue A)] [CharZero (Residue B)]
    (a : K → Residue A) (b : L → Residue B),
    Henselian A → Henselian B → IsAngularComponent A a → IsAngularComponent B b →
    ∀ (r : Residue A →+* Residue B) (s : Gamma A →+ Gamma B), StrictMono s →
    ∀ (E : Subfield K) (f : E →+* L),
    (∀ t : Residue A, ∃ z : E, residue A z = t) →
    (∀ z : E, value B (f z) = WithTop.map s (value A z) ∧ b (f z) = r (a z)) →
    ∀ g : Gamma A, (∀ z : E, value A z ≠ ↑g) →
    ∃ (D : Subfield K) (h : E ≤ D) (F : D →+* L),
      (∀ z : E, F ⟨z, h z.property⟩ = f z) ∧
      (∀ z : D, value B (F z) = WithTop.map s (value A z) ∧ b (F z) = r (a z)) ∧
      ∃ x : D, value A x = ↑g

end JointFoundations.FND03.Valued
