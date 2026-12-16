import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.Marks
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.Lists
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ShiftLimits.PrimeListTailSpec

open ListsSpec

noncomputable section

abbrev goodShift (N : ℕ+) (n : ℕ) (h : ℤ) : Prop :=
  1 ≤ (n : ℤ) + h ∧ (n : ℤ) + h ≤ ((N : ℕ) : ℤ)

def truncationError (N n : ℕ) (δ : ℝ) : ℝ :=
  ‖primeFactorLengthsAt N n - truncateLengths δ (primeFactorLengthsAt N n)‖

def discardedPrimeMassStatement : Prop :=
  ∀ (N n : ℕ) (δ : ℝ), 1 < N → 0 < δ →
    truncationError N n δ =
      (∑ p ∈ LocalUniformity.primesUpTo ((N : ℝ) ^ δ),
        (n.factorization p : ℝ) * Real.log (p : ℝ)) / Real.log (N : ℝ)

-- The finite average is the expectation under the uniform law on [1,N].
-- It is restricted to the good input event and works also for shift zero.
def expectedDiscardedPrimeMassStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (N : ℕ+) (h : ℤ), 1 < (N : ℕ) →
      (∑ n ∈ Finset.Icc 1 (N : ℕ),
        if goodShift N n h then truncationError N ((n : ℤ) + h).toNat δ else 0) /
        (N : ℝ) ≤ δ + C / Real.log (N : ℝ)

def primeListRenormalizationStatement : Prop :=
  ∀ N n : ℕ, 1 < n → n ≤ N →
    ‖primeFactorLengths n - primeFactorLengthsAt N n‖ =
      1 - Real.log (n : ℝ) / Real.log (N : ℝ)

def primeListBoundaryStatement : Prop :=
  ∀ (H : Finset ℤ) (N : ℕ+),
    ((ProcessSpec.uniformPrefix N : Measure ℕ) {n | ∃ h ∈ H, ¬ goodShift N n h}).toReal ≤
      (∑ h ∈ H, (h.natAbs : ℝ)) / (N : ℝ)

def primeListRenormalizationInProbabilityStatement : Prop :=
  ∀ (H : Finset ℤ) (N : ℕ → ℕ+), Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∀ (outside insideCutoff : ℕ → ProcessSpec.Path LengthSequence) (ε : ℝ), 0 < ε →
      Tendsto (fun j =>
        ((ProcessSpec.uniformPrefix (N j) : Measure ℕ)
          {n | ∃ h ∈ H, ε <
            ‖MarksSpec.extendObservation (N j) primeFactorLengths (outside j) ((n : ℤ) + h) -
             MarksSpec.extendObservation (N j) (primeFactorLengthsAt (N j : ℕ))
               (insideCutoff j) ((n : ℤ) + h)‖}).toReal) atTop (𝓝 0)

end
end ShiftLimits.PrimeListTailSpec
