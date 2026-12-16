import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PositiveConvolution

open Filter Finset MeasureTheory
open scoped Topology ContDiff
open OrdinaryV89
open OrdinaryV89.PositiveConvolutionSpec (harmonicConstant divisorSum)

namespace ShiftLimits.Classical.NegativeSpec

/-- Prime values alone imply strong aperiodicity at every fixed positive polynomial height. -/
def negativePrimesStatement : Prop :=
  ∀ b : ArithmeticSequence, (∀ p : ℕ, p.Prime → b p = -1) →
    ∀ A : ℝ, 0 < A → DAtHeight A b

def negativePrimesDStatement : Prop :=
  ∀ b : ArithmeticSequence, (∀ p : ℕ, p.Prime → b p = -1) → D b

def moebiusStatement : Prop :=
  ∀ A : ℝ, 0 < A → DAtHeight A moebius

def liouvilleStatement : Prop :=
  ∀ A : ℝ, 0 < A → DAtHeight A liouville

/-- For a real nonprincipal character, the harmonic series is taken in increasing order. -/
def harmonicConvergesStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    (∀ a : ZMod q, (χ a).im = 0) → χ ≠ 1 →
      Tendsto (fun N : ℕ => ∑ n ∈ range N, (characterSequence χ (n + 1)).re / (↑(n + 1) : ℝ))
        atTop (𝓝 (harmonicConstant χ))

def harmonicPositiveStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    (∀ a : ZMod q, (χ a).im = 0) → χ ≠ 1 → 0 < harmonicConstant χ

open _root_.Classical in
def primeReciprocalDivergesStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    (∀ a : ZMod q, (χ a).im = 0) → χ ≠ 1 →
      ¬ Summable (fun p : ℕ =>
        (if p.Prime ∧ characterSequence χ p = 1 then 1 else 0) / (p : ℝ))

open _root_.Classical in
def divisorSumBoundStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    (∀ a : ZMod q, (χ a).im = 0) →
      ∀ n : ℕ, 0 < n → (if IsSquare n then 1 else 0) ≤ divisorSum χ n

/-- The smoothed divisor sum has a square-root lower bound and an error of order
    `Y ^ (1 / 3)`, with constants uniform over the characters of the fixed modulus. -/
def smoothedAsymptoticStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (W : ℝ → ℝ),
    ContDiff ℝ ∞ W → Function.support W ⊆ Set.Ioo (1 / 2 : ℝ) 3 →
    (∀ x, 0 ≤ W x) → (∀ x ∈ Set.Icc 1 2, 1 ≤ W x) →
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (χ : DirichletCharacter ℂ q), (∀ a : ZMod q, (χ a).im = 0) → χ ≠ 1 →
        let S := ∑' n : ℕ, divisorSum χ n * W ((n : ℝ) / Y)
        c * Real.sqrt Y ≤ S ∧
          |S - Y * harmonicConstant χ * (∫ x, W x)| ≤ C * Y ^ (1 / 3 : ℝ)

end ShiftLimits.Classical.NegativeSpec
