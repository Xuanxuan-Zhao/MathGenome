import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.HFixedAP

open Filter Finset

namespace ArithmeticShiftLaws.ProgressionIntervals.Spec

def IntervalPrimesType := ∀ {q : ℕ}, ZMod q → ℝ → ℝ → Finset ℕ

/-- The primes of the class `b` in the closed interval `[x, (1 + δ) * x]`. -/
noncomputable def intervalPrimes {q : ℕ} (b : ZMod q) (δ x : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊(1 + δ) * x⌋₊).filter fun p : ℕ ↦ x ≤ (p : ℝ) ∧ p.Prime ∧ (p : ZMod q) = b

/-- For each fixed modulus and relative interval length, the prime count has a
positive lower bound of order `x / log x`, uniformly over the reduced classes. -/
def PrimeCountLowerBound : Prop :=
  ∀ {q : ℕ} [NeZero q] {δ : ℝ}, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∀ b : ZMod q, IsUnit b →
      c * (x / Real.log x) ≤ ((intervalPrimes b δ x).card : ℝ)

/-- The corresponding lower bound for the sum of reciprocals of the primes. -/
def ReciprocalMassLowerBound : Prop :=
  ∀ {q : ℕ} [NeZero q] {δ : ℝ}, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∀ b : ZMod q, IsUnit b →
      c / Real.log x ≤ ∑ p ∈ intervalPrimes b δ x, (p : ℝ)⁻¹

end ArithmeticShiftLaws.ProgressionIntervals.Spec
