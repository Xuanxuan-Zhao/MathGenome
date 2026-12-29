import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Basic

namespace Specs.FourVolumes.AN01

/-- Rational bisection for AN01-C01-04. The initial endpoints witness
nonemptiness and properness. The two endpoint inequalities express nesting. -/
def CutRecursion : Prop :=
  ∀ (L : Set ℚ) (a b : ℚ),
    (∀ ⦃q r : ℚ⦄, q ∈ L → r < q → r ∈ L) →
    a ∈ L → b ∉ L →
    ∃ l u : ℕ → ℚ, l 0 = a ∧ u 0 = b ∧
      ∀ n : ℕ, l n ∈ L ∧ u n ∉ L ∧ l n < u n ∧
        l n ≤ l (n+1) ∧ u (n+1) ≤ u n ∧
        u n - l n = (1/2 : ℚ)^n * (b - a) ∧
        (let m := (l n + u n) / 2
         (m ∈ L → l (n+1) = m ∧ u (n+1) = u n) ∧
         (m ∉ L → l (n+1) = l n ∧ u (n+1) = m))

end Specs.FourVolumes.AN01
