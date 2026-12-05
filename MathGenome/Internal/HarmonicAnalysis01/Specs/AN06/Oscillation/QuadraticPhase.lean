import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Filter MeasureTheory
open scoped Asymptotics ContDiff

namespace Specs.AN06.Oscillation

/-- The quadratic model in the proof of one-dimensional stationary phase. -/
def quadraticPhaseType : Prop :=
  ∀ (b : ℝ → ℂ), ContDiff ℝ ∞ b → HasCompactSupport b →
    ∀ (s : ℝ), (s = -1 ∨ s = 1) →
      (fun L : ℝ =>
        (∫ y : ℝ, Complex.exp ((L : ℂ) * (s : ℂ) * (y : ℂ) ^ 2 / 2 * Complex.I) * b y) -
          (Real.sqrt (2 * Real.pi / L) : ℂ) *
            Complex.exp ((Real.pi : ℂ) * (s : ℂ) / 4 * Complex.I) * b 0)
        =O[atTop] (fun L : ℝ => L ^ (-(3 / 2) : ℝ))

end Specs.AN06.Oscillation
