import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open scoped BigOperators
open MeasureTheory

namespace LocalUniformity.PerronSpec

noncomputable section

/-- The truncation weight at an integer endpoint is one. -/
def weight (T z : ℝ) : ℝ :=
  if z = 1 then 1 else min 1 ((T * |Real.log z|)⁻¹)

def weightType := ℝ → ℝ → ℝ

/-- The powers of the positive real bases in the formula use their real logarithms. -/
def positivePower (z : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((Real.log z : ℂ) * s)

/-- Shift the summation index so that the Dirichlet series starts at one. -/
def dirichletSeries (b : ArithmeticSequence) (s : ℂ) : ℂ :=
  ∑' n : ℕ, b (n + 1) * positivePower (n + 1 : ℝ) (-s)

def absolutelyConvergent (b : ArithmeticSequence) (c : ℝ) : Prop :=
  Summable fun n : ℕ => ‖b (n + 1)‖ * (n + 1 : ℝ) ^ (-c)

def linePoint (c t : ℝ) : ℂ :=
  (c : ℂ) + (t : ℂ) * Complex.I

/-- Parametrize the vertical contour by s = c + i t, so ds = i dt. -/
def verticalTerm (b : ArithmeticSequence) (c T x : ℝ) : ℂ :=
  (∫ t in -T..T,
      dirichletSeries b (linePoint c t) * positivePower x (linePoint c t) /
        linePoint c t) / (↑(2 * Real.pi) : ℂ)

def errorSum (b : ArithmeticSequence) (c T x : ℝ) : ℝ :=
  ∑' n : ℕ, ‖b (n + 1)‖ * (x / (n + 1 : ℝ)) ^ c * weight T (x / (n + 1 : ℝ))

def truncatedFormula : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (b : ArithmeticSequence) (c T x : ℝ), 0 < c → 1 ≤ T → 0 < x →
      absolutelyConvergent b c →
      ‖(∑ n ∈ initialSegment ⌊x⌋₊, b n) - verticalTerm b c T x‖ ≤ C * errorSum b c T x

/-- Both ends of the range of positive integers are included. -/
def comparableIntegers (x : ℝ) : Finset ℕ :=
  Finset.Icc (max 1 ⌈x / 2⌉₊) ⌊2 * x⌋₊

def comparableWeightBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T x : ℝ, 1 ≤ T → T ≤ x →
    (∑ n ∈ comparableIntegers x, weight T (x / n)) ≤ C * (x / T) * Real.log (2 * T)

end

end LocalUniformity.PerronSpec
