import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open scoped BigOperators

namespace ComplexShiftLimits.Specs

def combinationPhaseType : Type :=
  (K : ℕ) → (Fin (K + 1) → ℝ) → ℝ → ℝ

/-- The real phase on positive arguments, with the inverse-power term indexed
by `a = j.val + 1`. Lean's total real operations extend it to all real inputs. -/
noncomputable def combinationPhaseValue : combinationPhaseType :=
  fun K Λ x =>
    Λ 0 * Real.log x +
      ∑ j : Fin K, (-1 : ℝ) ^ j.val * Λ j.succ / ((j.val + 1 : ℕ) * x ^ (j.val + 1))

def combinationIntegralType : Type :=
  (K : ℕ) → (Fin (K + 1) → ℝ) → ℂ

/-- The oscillatory integral of the common phase against Lebesgue measure.
The interval `(0, 1]` uses the phase only at positive arguments. -/
noncomputable def combinationIntegralValue : combinationIntegralType :=
  fun K Λ => ∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * (combinationPhaseValue K Λ x : ℂ))

end ComplexShiftLimits.Specs
