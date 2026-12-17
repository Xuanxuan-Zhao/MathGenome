import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

open scoped BigOperators

namespace ArithmeticShiftLaws.PrimeRatioPairs.Spec

/-- The two lists of primes of §16, indexed by the same finite ordinal. -/
def ExistsPrimeRatioPairs : Prop :=
  ∀ {q : ℕ} [NeZero q] (a : ZMod q), IsUnit a →
    ∀ {ratio η : ℝ}, 0 < ratio → 0 < η → ∀ B₀ : ℝ,
      ∃ (n : ℕ) (p l : Fin n → ℕ),
        Function.Injective p ∧ Function.Injective l ∧ (∀ i j, p i ≠ l j) ∧
        (∀ i, (p i).Prime ∧ (l i).Prime ∧
          (p i : ZMod q) = 1 ∧ (l i : ZMod q) = a ∧
          |(l i : ℝ) / (p i : ℝ) - ratio| < η) ∧
        B₀ ≤ ∑ i, (p i : ℝ)⁻¹

end ArithmeticShiftLaws.PrimeRatioPairs.Spec
