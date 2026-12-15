import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.WindowDefs

open scoped BigOperators

namespace OrdinaryV89.PartialLogSpec

/-- On the half-open window the harmonic mass differs from the log scale by at most one. -/
def harmonicMassStatement : Prop :=
  ∀ X W : ℝ, 2 ≤ W → W ≤ X →
    |(∑ n ∈ logWindow X W, (1 : ℝ) / n) - log W| ≤ 1

/-- An affine bound on the norm of the prefix sums gives a quantitative weighted bound. -/
def weightedSumBoundStatement : Prop :=
  ∀ (a : ArithmeticSequence) (ε C : ℝ), 0 ≤ ε → 0 ≤ C →
    (∀ t : ℝ, 1 ≤ t → ‖∑ n ∈ prefixIndices t, a n‖ ≤ ε * t + C) →
    ∀ X W : ℝ, 2 ≤ W → W ≤ X →
      ‖∑ n ∈ logWindow X W, a n / (n : ℂ)‖ ≤ ε * log W + 3 * (ε + C)

/-- A common uniform prefix limit is also the uniform logarithmic-window limit
for either convention at the lower endpoint. -/
def uniformLogLimitStatement : Prop :=
  ∀ {ι : Type*} (a : ι → ArithmeticSequence) (L : ℂ) (M : ℝ), 0 ≤ M →
    (∀ i n, 0 < n → ‖a i n‖ ≤ M) →
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ i, ‖prefixAverage (N : ℝ) (a i) - L‖ < ε) →
    ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℝ, 2 ≤ W₀ ∧
      ∀ X W : ℝ, W₀ ≤ W → W ≤ X → ∀ i,
        ‖logAverage X W (a i) - L‖ < ε ∧
          ‖LocalUniformity.logAverage X W (a i) - L‖ < ε

end OrdinaryV89.PartialLogSpec
