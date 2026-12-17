import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Specs.ArithmeticShiftLaws.RealFourier

def transformType := (ℝ → ℂ) → ℝ → ℂ

/-- The positive-sign angular frequency convention used in §5. -/
def transform (f : ℝ → ℂ) (v : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (Complex.I * v * x)

/-- The negative-sign angular frequency convention used in §9. -/
def transformNeg (f : ℝ → ℂ) (v : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (-(Complex.I * v * x))

def inversion : Prop :=
  ∀ (f : ℝ → ℂ), HasCompactSupport f → ContDiff ℝ 2 f →
    ∀ x : ℝ,
      f x = (2 * (Real.pi : ℂ))⁻¹ *
        ∫ v : ℝ, transform f v * Complex.exp (-(Complex.I * v * x))

def inversionNeg : Prop :=
  ∀ (f : ℝ → ℂ), HasCompactSupport f → ContDiff ℝ 2 f →
    ∀ x : ℝ,
      f x = (2 * (Real.pi : ℂ))⁻¹ *
        ∫ v : ℝ, transformNeg f v * Complex.exp (Complex.I * v * x)

def decay : Prop :=
  ∀ (f : ℝ → ℂ), HasCompactSupport f → ContDiff ℝ 2 f →
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, ‖transform f v‖ ≤ C / (1 + v ^ 2)

def decayNeg : Prop :=
  ∀ (f : ℝ → ℂ), HasCompactSupport f → ContDiff ℝ 2 f →
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, ‖transformNeg f v‖ ≤ C / (1 + v ^ 2)

def weightedPlancherel : Prop :=
  ∀ (f : ℝ → ℂ), HasCompactSupport f → ContDiff ℝ ∞ f →
    Integrable (fun v : ℝ ↦ (1 + v ^ 2) * ‖transform f v‖ ^ 2) ∧
    (∫ v : ℝ, (1 + v ^ 2) * ‖transform f v‖ ^ 2) =
      2 * Real.pi * ((∫ x : ℝ, ‖f x‖ ^ 2) + (∫ x : ℝ, ‖deriv f x‖ ^ 2))

def gaussian : Prop :=
  ∀ t : ℝ,
    (∫ x : ℝ, (Real.exp (-x ^ 2) : ℂ) * Complex.exp (Complex.I * t * x)) =
      (Real.sqrt Real.pi * Real.exp (-(t ^ 2) / 4) : ℝ)

end Specs.ArithmeticShiftLaws.RealFourier
