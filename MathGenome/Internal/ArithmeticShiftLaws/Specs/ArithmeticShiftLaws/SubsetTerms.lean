import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

open scoped BigOperators

namespace ArithmeticShiftLaws.Specs

/-- A sum of product terms with a nonzero value on each singleton and zero
on every subset of size at least two has at least as many terms as indices.
The value at the empty subset is arbitrary. -/
def subsetTerms : Prop :=
  ∀ (s t : ℕ) (F : Finset (Fin s) → ℂ) (c : Fin t → ℂ)
      (z : Fin t → Fin s → ℂ),
    (∀ i, F {i} ≠ 0) →
    (∀ S, 2 ≤ S.card → F S = 0) →
    (∀ S, F S = ∑ j : Fin t, c j * ∏ i ∈ S, z j i) →
    s ≤ t

end ArithmeticShiftLaws.Specs
