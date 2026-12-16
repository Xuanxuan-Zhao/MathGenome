import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.ValuationCost
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Filter
open scoped BigOperators

namespace ShiftLimits.RotationTailData

noncomputable section

open ValuationCostSpec

def chordWeight (w : Phase) (p : ℕ) : ℝ :=
  if p.Prime then ‖1 - (w p : ℂ)‖ ^ 2 / (p : ℝ) else 0

def angle (w : Phase) (p : ℕ) : ℝ := Complex.arg (w p : ℂ)

def angleWeight (w : Phase) (p : ℕ) : ℝ :=
  if p.Prime then angle w p ^ 2 / (p : ℝ) else 0

def truncate (w : Phase) (B : ℕ) : Phase :=
  Phase.ofPrimeValues (fun p ↦ if p ≤ B then w p else 1)

def tailPrimes (B N : ℕ) : Finset ℕ :=
  (primesUpTo N).filter (fun p ↦ B < p)

/-- The fourth-power comparison encodes the exact cutoff (p le N^{1/4}). -/
def smallPrimes (B N : ℕ) : Finset ℕ :=
  (tailPrimes B N).filter (fun p ↦ p ^ 4 ≤ N)

def largePrimes (B N : ℕ) : Finset ℕ :=
  (tailPrimes B N).filter (fun p ↦ N < p ^ 4)

def divides (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

def rotation (w : Phase) (B N : ℕ) : Circle :=
  Circle.exp (∑ p ∈ smallPrimes B N, angle w p / (p : ℝ))

def error (w : Phase) (B N : ℕ) (n : ℤ) : ℝ :=
  ‖w.zeroExtend n - (rotation w B N : ℂ) * (truncate w B).zeroExtend n‖

def shiftedError (w : Phase) (B N : ℕ) (h : ℤ) : ℝ :=
  average N (fun n ↦ error w B N ((n : ℤ) + h))

end
end ShiftLimits.RotationTailData

namespace ShiftLimits.RotationTailSpec

noncomputable section

open RotationTailData ValuationCostSpec

def phaseAngles : Prop :=
  ∀ w : Phase, (∀ p : ℕ, Circle.exp (angle w p) = w p ∧ |angle w p| ≤ Real.pi) ∧
    (Summable (chordWeight w) → Summable (angleWeight w))

def smallSecondMoment : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Phase) (B N : ℕ), 0 < N →
    average N (fun n ↦ (∑ p ∈ smallPrimes B N,
      angle w p * (divides p n - 1 / (p : ℝ))) ^ 2) ≤
        ∑ p ∈ smallPrimes B N, angleWeight w p + C / Real.sqrt (N : ℝ)

def largeSecondMoment : Prop :=
  ∀ (w : Phase) (B N : ℕ), 0 < N →
    average N (fun n ↦ (∑ p ∈ largePrimes B N, angle w p * divides p n) ^ 2) ≤
      4 * ∑ p ∈ largePrimes B N, angleWeight w p

def primePowerError : Prop :=
  ∀ (w : Phase) (B N : ℕ), 0 < N →
    average N (indicatorError (tailPrimes B N) w) ≤
      4 * ∑ p ∈ tailPrimes B N, 1 / (p : ℝ) ^ 2

def endpointError : Prop :=
  ∀ (w : Phase) (B N : ℕ) (h : ℤ), 0 < N →
    |shiftedError w B N h - shiftedError w B N 0| ≤ 2 * (h.natAbs : ℝ) / (N : ℝ)

/-- The iterated upper-limit assertion in its equivalent uniform eventual form.
This also gives the assertion along any sequence of cutoffs tending to infinity. -/
def approximation : Prop :=
  ∀ (w : Phase), Summable (chordWeight w) → ∀ (h : ℤ) (ε : ℝ), 0 < ε →
    ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop, shiftedError w B N h ≤ ε

end
end ShiftLimits.RotationTailSpec
