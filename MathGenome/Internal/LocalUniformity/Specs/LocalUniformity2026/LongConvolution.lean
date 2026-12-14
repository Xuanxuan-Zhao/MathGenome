import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Euler
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Width
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.SmoothNumbers

open scoped BigOperators

namespace LocalUniformity.LongConvolutionSpec

noncomputable section

def smoothPart (f : ArithmeticSequence) (y : ℝ) : ArithmeticSequence :=
  fun n => if n ∈ Nat.factoredNumbers (primesUpTo y) then f n else 0

def roughPart (f : ArithmeticSequence) (y : ℝ) : ArithmeticSequence :=
  fun n => if n ≠ 0 ∧ ∀ p ∈ n.primeFactors, y < (p : ℝ) then f n else 0

def roughMangoldt (f : ArithmeticSequence) (y : ℝ) : ArithmeticSequence :=
  EulerSpec.mangoldtTwist (roughPart f y)

def smoothSeries (f : ArithmeticSequence) (y : ℝ) : ℂ → ℂ :=
  EulerSpec.dirichletSeries (smoothPart f y)

def roughSeries (f : ArithmeticSequence) (y : ℝ) : ℂ → ℂ :=
  EulerSpec.dirichletSeries (roughPart f y)

def positiveUpTo (z : ℝ) : Finset ℕ := Finset.Icc 1 ⌊z⌋₊

def roughPolynomial (f : ArithmeticSequence) (X y : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ (positiveUpTo (X / y)).filter (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) < X / y),
    roughMangoldt f y n * (n : ℂ) ^ (-s)

def splitPoint (Δ X w : ℝ) : ℝ := max w (Real.log X ^ (6 / WidthSpec.rho0 Δ))

def shiftLimit (y : ℝ) : ℝ := 1 / Real.log y

def integrationLine (X : ℝ) : ℝ := 1 + 1 / Real.log X

def onLine (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I

def weightedQuadruples (f : ArithmeticSequence) (y z α β : ℝ) : ℂ :=
  ∑ m ∈ positiveUpTo z, ∑ k ∈ positiveUpTo (z / m),
    ∑ l ∈ positiveUpTo (z / (m * k)), ∑ n ∈ positiveUpTo (z / (m * k * l)),
      smoothPart f y m * roughPart f y n * roughMangoldt f y k * roughMangoldt f y l *
        Complex.ofReal ((k * l * n : ℝ) ^ (-α : ℝ)) * Complex.ofReal ((l * n : ℝ) ^ (-β : ℝ))

def commonIntegral (f : ArithmeticSequence) (y z : ℝ) : ℂ :=
  ∫ α in (0 : ℝ)..shiftLimit y, ∫ β in (0 : ℝ)..(2 * shiftLimit y),
    weightedQuadruples f y z α β

def firstRemainder (f : ArithmeticSequence) (y z : ℝ) : ℂ :=
  ∑ m ∈ positiveUpTo z, ∑ n ∈ positiveUpTo (z / m),
    smoothPart f y m * roughPart f y n * Complex.ofReal ((n : ℝ) ^ (-shiftLimit y : ℝ))

def secondRemainder (f : ArithmeticSequence) (y z : ℝ) : ℂ :=
  ∫ α in (0 : ℝ)..shiftLimit y,
    ∑ m ∈ positiveUpTo z, ∑ k ∈ positiveUpTo (z / m), ∑ n ∈ positiveUpTo (z / (m * k)),
      smoothPart f y m * roughMangoldt f y k * roughPart f y n *
        Complex.ofReal ((k : ℝ) ^ (-α : ℝ)) * Complex.ofReal ((n : ℝ) ^ (-2 * shiftLimit y - α : ℝ))

def factorizationStatement : Prop :=
  ∀ (f : ArithmeticSequence), CompletelyMultiplicative f →
    ∀ (y : ℝ) (j : ℕ), 0 < j →
      (∑ d ∈ j.divisors, smoothPart f y d * roughPart f y (j / d)) = f j

def smoothAbsoluteStatement : Prop :=
  ∃ C Y : ℝ, 0 < C ∧ 2 ≤ Y ∧ ∀ y : ℝ, Y ≤ y →
    ∀ (f : ArithmeticSequence), OneBounded f →
      ∀ s : ℂ, 1 - 2 * shiftLimit y ≤ s.re →
        let terms := fun n => ‖LSeries.term (smoothPart f y) s n‖
        Summable terms ∧ (∑' n, terms n) ≤ C * Real.log y

def smoothRatioStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
      ∀ X w : ℝ, X₀ ≤ X → 1 ≤ w → w ≤ X ^ (1 / 3 : ℝ) →
        ∀ f : ArithmeticSequence, OneBounded f → CompletelyMultiplicative f → f 1 = 1 →
          ∀ α u t : ℝ, α ∈ Set.Icc 0 (shiftLimit (splitPoint Δ X w)) →
            u ∈ Set.Icc 0 (shiftLimit (splitPoint Δ X w)) →
            let y := splitPoint Δ X w
            let c := integrationLine X
            smoothSeries f y (onLine (c + u) t) ≠ 0 ∧
            ‖smoothSeries f y (onLine (c - α - u) t) /
              smoothSeries f y (onLine (c + u) t)‖ ≤ C

def roughAbsoluteStatement : Prop :=
  ∃ C Y : ℝ, 0 < C ∧ 2 ≤ Y ∧ ∀ y : ℝ, Y ≤ y →
    ∀ (f : ArithmeticSequence), OneBounded f →
      let terms := fun n => ‖LSeries.term (roughPart f y) ((1 + 2 * shiftLimit y : ℝ) : ℂ) n‖
      Summable terms ∧ (∑' n, terms n) ≤ C

def integralIdentityStatement : Prop :=
  ∀ (f : ArithmeticSequence), CompletelyMultiplicative f →
    ∀ y z : ℝ, 1 < y → 1 ≤ z →
      commonIntegral f y z =
        (∑ j ∈ positiveUpTo z, f j) - firstRemainder f y z - secondRemainder f y z

def integralEstimateStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
      ∀ X w : ℝ, X₀ ≤ X → 1 ≤ w → w ≤ X ^ (1 / 3 : ℝ) →
        ∀ f : ArithmeticSequence, OneBounded f → CompletelyMultiplicative f → f 1 = 1 →
          ∀ z : ℝ, (z = X ∨ z = X / w) →
            let y := splitPoint Δ X w
            let error := C * (z * Real.log y / Real.log X)
            ‖commonIntegral f y z - ∑ j ∈ positiveUpTo z, f j‖ ≤ error ∧
              ‖firstRemainder f y z‖ ≤ error ∧ ‖secondRemainder f y z‖ ≤ error

end

end LocalUniformity.LongConvolutionSpec
