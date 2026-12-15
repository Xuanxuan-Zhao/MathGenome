import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs

open scoped BigOperators

namespace OrdinaryV89.LocalAdjustSpec

/-- Fixed dilation preserves the class of finite complex linear combinations of
one-bounded multiplicative functions on positive integers. -/
def dilationStatement : Prop :=
  ∀ (f : ArithmeticSequence) (d : ℕ), OneBounded f → Multiplicative f → 0 < d →
    ∃ (k : ℕ) (c : Fin k → ℂ) (g : Fin k → ArithmeticSequence),
      (∀ i, OneBounded (g i) ∧ Multiplicative (g i)) ∧
      ∀ m : ℕ, 0 < m → f (d * m) = ∑ i, c i * g i m

/-- Division by a fixed positive integer, with value zero off its multiples,
has the same finite expansion property. -/
def supportedDivisionStatement : Prop :=
  ∀ (f : ArithmeticSequence) (d : ℕ), OneBounded f → Multiplicative f → 0 < d →
    ∃ (k : ℕ) (c : Fin k → ℂ) (g : Fin k → ArithmeticSequence),
      (∀ i, OneBounded (g i) ∧ Multiplicative (g i)) ∧
      ∀ m : ℕ, 0 < m → (if d ∣ m then f (m / d) else 0) = ∑ i, c i * g i m

end OrdinaryV89.LocalAdjustSpec
