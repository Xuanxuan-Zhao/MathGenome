import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration
import Mathlib.Data.Finset.Card

namespace PC2D1.FND05.SimpleConstruction
open Enumeration

/-- One partial computable choice per requirement, with the initial segment bound
expressed for all finite subsets of the closed segment. -/
def Spec.existsSimple : Prop :=
  ∃ S : Set ℕ, Simple S ∧
    (∃ f : ℕ → Part ℕ, Partrec f ∧ S = {x | ∃ e, x ∈ f e} ∧
      (∀ e x, x ∈ f e → 2 * e < x ∧ x ∈ W e) ∧
      (∀ e, (∃ x ∈ W e, 2 * e < x) → (f e).Dom)) ∧
    ∀ (n : ℕ) (t : Finset ℕ), (∀ x ∈ t, x ∈ S ∧ x ≤ 2 * n) → t.card ≤ n

end PC2D1.FND05.SimpleConstruction
