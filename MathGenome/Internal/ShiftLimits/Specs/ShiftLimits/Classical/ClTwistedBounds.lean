import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OddEuler

open Filter OrdinaryV89
open scoped BigOperators

namespace ShiftLimits.Classical.ClTwistedBoundsSpec

open OrdinaryV89.OddEulerSpec (oddCharacter summand twistedCoefficient)

/-- The odd weight is realized by inducing the character to level `lcm q 2`. -/
def oddSummandInduced : Prop :=
  ∀ {q : ℕ} [NeZero q] (b : ArithmeticSequence)
    (χ : DirichletCharacter ℂ q) (v X : ℝ) (n : ℕ),
    letI : NeZero (q.lcm 2) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (by decide)⟩
    summand b χ v X n =
      twistedCoefficient b (oddCharacter χ) v n *
        (↑((n : ℝ) ^ (-1 - (Real.log X)⁻¹)) : ℂ)

/-- Absolute convergence, nonvanishing and a uniform error in the odd prime sum. -/
def logarithmEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v X : ℝ), 3 ≤ X →
      Summable (fun n => ‖summand b χ v X n‖) ∧
      (∑' n, summand b χ v X n) ≠ 0 ∧
      |Real.log ‖∑' n, summand b χ v X n‖ -
        ∑ p ∈ (LocalUniformity.primesUpTo X).filter (fun p => 3 ≤ p),
          (twistedCoefficient b χ v p).re / (p : ℝ)| ≤ C

/-- The distance uses all primes up to `X` and the original character. -/
def lowerBound : Prop :=
  ∀ K : ℝ, ∃ c : ℝ, 0 < c ∧
    ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v X : ℝ), 3 ≤ X →
      pretentiousDistanceSq b (characterTwist χ v) X ≤ K →
      c * Real.log X ≤ ‖∑' n, summand b χ v X n‖

/-- The constant is absolute and the eventual cutoff is uniform in the frequency. -/
def meanBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (b : ArithmeticSequence), OneBounded b → CompletelyMultiplicative b → D b →
    ∀ (A : ℝ), 1 ≤ A → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀ K : ℝ, 1 < K →
      ∀ᶠ X in atTop, ∀ v : ℝ, |v| ≤ X ^ A →
        ‖twistedPrefixAverage b χ v X‖ ≤ C *
          (Real.exp (-Real.exp (-K) * minimumDistanceSq b χ (A + 1) X) +
            K⁻¹ + Real.log (Real.log X) / Real.log X)

end ShiftLimits.Classical.ClTwistedBoundsSpec
