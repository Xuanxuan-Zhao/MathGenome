import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter MeasureTheory Set
open scoped Asymptotics ContDiff

namespace Specs.AN06.Oscillation

/-- Stationary phase at one nondegenerate critical point (AN06-D03-03).
The open interval is represented by an open order-connected set `U`, and the
amplitude is represented on the real line by its zero extension. -/
def stationaryPhaseType : Prop :=
  ∀ (U : Set ℝ) (φ : ℝ → ℝ) (u : ℝ → ℂ) (t₀ : ℝ),
    IsOpen U → OrdConnected U →
    ContDiffOn ℝ ∞ φ U → ContDiffOn ℝ ∞ u U →
    HasCompactSupport u → tsupport u ⊆ U → t₀ ∈ tsupport u →
    deriv φ t₀ = 0 → (∀ t ∈ tsupport u, deriv φ t = 0 → t = t₀) →
    deriv (deriv φ) t₀ ≠ 0 →
    let D := deriv (deriv φ) t₀
    let s := Real.sign D
    (fun L : ℝ =>
      (∫ t in U, Complex.exp ((↑(L * φ t) : ℂ) * Complex.I) * u t) -
        Complex.exp ((↑(L * φ t₀ + Real.pi * s / 4) : ℂ) * Complex.I) *
          u t₀ * (Real.sqrt (2 * Real.pi / (L * |D|)) : ℂ))
      =O[atTop] (fun L : ℝ => L ^ (-(3 / 2) : ℝ))

end Specs.AN06.Oscillation
