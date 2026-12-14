import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Algebra.Ring.Periodic

open scoped BigOperators

namespace LocalUniformity.SquareRemovalSpec

noncomputable section

def cutoffType := ℝ → ArithmeticSequence

/-- The product of the indicators excluding square divisibility by primes at most (P). -/
def cutoff (P : ℝ) : ArithmeticSequence :=
  fun m => ∏ p ∈ primesUpTo P, (1 - if p ^ 2 ∣ m then (1 : ℂ) else 0)

def periodicStatement : Prop :=
  ∀ P : ℝ, 2 ≤ P →
    Function.Periodic (cutoff P) (∏ p ∈ primesUpTo P, p ^ 2)

def logBoundStatement : Prop :=
  ∀ a b : ℕ, 1 ≤ a →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P X ω : ℝ, 2 ≤ P → LogAdmissible X ω →
      ‖logAverage X ω
        (fun n => (‖cutoff P (a * n + b) - moebius (a * n + b) ^ 2‖ : ℂ))‖ ≤ C / P

end

end LocalUniformity.SquareRemovalSpec
