import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.NumberTheory.Divisors

open Filter Finset MeasureTheory
open scoped Topology ContDiff

open Classical

namespace OrdinaryV89.PositiveConvolutionSpec

noncomputable section

/-- The ordered harmonic series of a real character, with the zero index contributing zero. -/
def harmonicConstant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℝ :=
  limUnder atTop (fun N : ℕ => ∑ n ∈ range N, (characterSequence χ n).re / (n : ℝ))

/-- The divisor sum of the character, regarded as a real number. -/
def divisorSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (characterSequence χ d).re

/-- The weight vanishes above the cutoff by the support condition in the estimates. -/
def weightedSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℝ) (Y : ℝ) : ℝ :=
  ∑ n ∈ range (⌊3 * Y⌋₊ + 1), divisorSum χ n * W ((n : ℝ) / Y)

def harmonicConstantType :=
  ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ

def divisorSumType :=
  ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℕ → ℝ

def weightedSumType :=
  ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → (ℝ → ℝ) → ℝ → ℝ

def harmonicConvergesStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsQuadratic → χ ≠ 1 →
    Tendsto (fun N : ℕ => ∑ n ∈ range N, (characterSequence χ n).re / (n : ℝ))
      atTop (𝓝 (harmonicConstant χ))

def harmonicPositiveStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsQuadratic → χ ≠ 1 →
    0 < harmonicConstant χ

def divisorSumBoundStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsQuadratic →
    ∀ n : ℕ, 0 < n → (if IsSquare n then 1 else 0) ≤ divisorSum χ n

def weightedEstimateStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (W : ℝ → ℝ),
    ContDiff ℝ ∞ W → Function.support W ⊆ Set.Ioo (1 / 2 : ℝ) 3 →
    (∀ x, 0 ≤ W x) → (∀ x ∈ Set.Icc 1 2, 1 ≤ W x) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (χ : DirichletCharacter ℂ q), χ.IsQuadratic → χ ≠ 1 →
        |weightedSum χ W Y - Y * harmonicConstant χ * (∫ x, W x)| ≤ C * Y ^ (1 / 3 : ℝ)

def weightedLowerBoundStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (W : ℝ → ℝ),
    ContDiff ℝ ∞ W → Function.support W ⊆ Set.Ioo (1 / 2 : ℝ) 3 →
    (∀ x, 0 ≤ W x) → (∀ x ∈ Set.Icc 1 2, 1 ≤ W x) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (χ : DirichletCharacter ℂ q), χ.IsQuadratic → χ ≠ 1 →
        c * Real.sqrt Y ≤ weightedSum χ W Y

def primeReciprocalDivergesStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsQuadratic → χ ≠ 1 →
    ¬ Summable (fun p : ℕ =>
      (if p.Prime ∧ characterSequence χ p = 1 then 1 else 0) / (p : ℝ))

end
end OrdinaryV89.PositiveConvolutionSpec
