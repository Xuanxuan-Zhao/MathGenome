import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs

open scoped BigOperators

namespace LocalUniformity.ScalarLeadingSpec

/-- Distance to the nearest integer, including at the points where either
nearest integer may be used. -/
noncomputable def integerDistance (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- The interval is lifted to the real line and then projected modulo one. -/
def HitsArc (x start length : ℝ) : Prop :=
  ∃ z : ℤ, start ≤ x - z ∧ x - z ≤ start + length

def SupportedOnSegment (N : ℕ) (a : IntegerSequence) : Prop :=
  ∀ n : ℤ, n ∉ Finset.Icc 1 (N : ℤ) → a n = 0

noncomputable def correlation (a : IntegerSequence) (N : ℕ) (h : ℤ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (N : ℤ), a (n + h) * conjugate (a n)

def shiftInequalityStatement : Prop :=
  ∀ (N K : ℕ) (a : IntegerSequence), 0 < K →
    OneBoundedOnIntegers a → SupportedOnSegment N a →
    ‖∑ n ∈ Finset.Icc 1 (N : ℤ), a n‖ ^ 2 ≤
      ((N : ℝ) + K) / (K : ℝ) ^ 2 *
        (∑ h ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
          (((K : ℝ) - |(h : ℝ)|) : ℂ) * correlation a N h).re

noncomputable def largePositiveShifts (N : ℕ) (a : IntegerSequence) (δ : ℝ) : Finset ℕ :=
  open Classical in
  (initialSegment (N - 1)).filter
    (fun h => δ ^ 2 * N / 16 ≤ ‖correlation a N (h : ℤ)‖)

def largePositiveOverlapsStatement : Prop :=
  ∀ (N : ℕ) (a : IntegerSequence) (δ : ℝ), 0 < δ →
    4 ≤ δ ^ 2 * N → OneBoundedOnIntegers a → SupportedOnSegment N a →
    δ * N ≤ ‖∑ n ∈ Finset.Icc 1 (N : ℤ), a n‖ →
    δ ^ 2 * N / 16 ≤ ((largePositiveShifts N a δ).card : ℝ) ∧
      ∀ h ∈ largePositiveShifts N a δ, δ ^ 2 * N / 16 ≤ ((N - h : ℕ) : ℝ)

def shortArcRecurrenceStatement : Prop :=
  ∀ (N : ℕ) (α start ε ρ : ℝ) (S : Finset ℕ),
    0 < ρ → 0 ≤ ε → ε ≤ ρ / 8 → 16 / ρ ^ 2 ≤ (N : ℝ) →
    S ⊆ initialSegment N → ρ * N ≤ (S.card : ℝ) →
    (∀ n ∈ S, HitsArc ((n : ℝ) * α) start ε) →
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 2 / ρ ∧
      integerDistance ((q : ℝ) * α) ≤ 8 * ε / (ρ ^ 2 * N)

def scalarLeadingCoefficientStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ (C : ℝ) (A : ℕ), 0 < C ∧
    ∀ (P : Polynomial ℝ) (N : ℕ) (δ : ℝ),
      P.natDegree ≤ d → 0 < N → 0 < δ →
      δ ≤ ‖finiteAverage (initialSegment N) (fun n => additivePhase (P.eval (n : ℝ)))‖ →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C / δ ^ A ∧
        integerDistance ((q : ℝ) * P.coeff d) ≤ C / δ ^ A / (N : ℝ) ^ d

end LocalUniformity.ScalarLeadingSpec
