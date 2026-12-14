import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeWeight

open scoped BigOperators

namespace LocalUniformity.PrimeStepsSpec

/-- The estimate is uniform in the admissible scale and in the values of the word.
The integer sequence represents the word by restriction to the interval. -/
def primeStepsStatement : Prop :=
  ∀ (k A : ℕ) (B : Fin (k + 1) → ℕ) (C : ℕ), PrimeWordCoefficients A B C →
    ∃ D : ℝ, 0 < D ∧ ∀ H : ℕ, PrimeBandAdmissible H →
      let I := PrimeWeightSpec.wordInterval (primeWordLength C H)
      ∀ b : IntegerSequence, (∀ n ∈ I.integers, ‖b n‖ ≤ 1) →
        ‖finiteAverage (primeBand H) (fun p =>
          finiteAverage (initialSegment H) (fun j =>
            ∏ i, b (↑(A * j + B i * p) : ℤ)))‖ ≤
          D * CubeSpec.intervalGowers (k + 2) I b

end LocalUniformity.PrimeStepsSpec
