import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.Marks
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

namespace ShiftLimits.LargeProductSpec

noncomputable section

/-- The reciprocal product mass of ordered distinct selections in the boundary layer. -/
def largeProductMass (B : Finset ℕ) (N k : ℕ) (η : ℝ) : ℝ :=
  ∑ p : Fin k → B,
    let P : ℕ := ∏ i, (p i : ℕ)
    if Function.Injective p ∧ (N : ℝ) ^ (1 - η) < (P : ℝ) ∧ P ≤ N
      then (1 : ℝ) / P else 0

abbrev largeProductMassType := type_of% @largeProductMass

/-- A uniform bound for every cutoff and every set of count primes of bounded mass. -/
def largeProductBoundStatement : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ C : ℝ, 0 ≤ C →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (B : Finset ℕ) (N : ℕ),
      2 ≤ N → (∀ p ∈ B, Nat.Prime p ∧ p ≤ N) →
      MarksSpec.reciprocalPrimeMass B ≤ C →
      ∀ η : ℝ, 0 < η → η < 1 / 2 →
        largeProductMass B N k η ≤ K * (η + 1 / Real.log (N : ℝ))

/-- The floor weight from uniform sampling vanishes above the cutoff. -/
def divisibilityWeightZeroStatement : Prop :=
  ∀ N P : ℕ, N < P → ((N / P : ℕ) : ℝ) / (N : ℝ) = 0

end

end ShiftLimits.LargeProductSpec
