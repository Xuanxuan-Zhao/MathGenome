import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Mertens
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open scoped BigOperators

namespace ComplexShiftLimits.BandIntegralSpec

/-- The primes in the half-open band `(N^a, N^b]` at the ordinary cutoff `N`. -/
noncomputable def primeBand (N : ℕ) (a b : ℝ) : Finset ℕ :=
  (LocalUniformity.primesUpTo ((N : ℝ) ^ b)).filter (fun p => (N : ℝ) ^ a < (p : ℝ))

/-- The prime-band Dirichlet polynomial with coefficients `v`. -/
noncomputable def bandPolynomial (N : ℕ) (a b : ℝ) (v : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeBand N a b, v p * (p : ℂ) ^ (-s)

/-- The unit-interval squared-norm bound, uniform in the interval and coefficients. -/
def bandIntegralStatement : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → b < 1 / 4 →
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ (v : ℕ → ℂ),
        (∀ p ∈ primeBand N a b, ‖v p‖ ≤ 1) → ∀ u : ℝ,
          (∫ t in u..(u + 1),
            ‖bandPolynomial N a b v
              (↑(1 + 1 / Real.log (N : ℝ)) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
            C / Real.log (N : ℝ)

end ComplexShiftLimits.BandIntegralSpec
