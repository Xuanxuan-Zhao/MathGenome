import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set

namespace ArithmeticShiftLaws

/-- The translate by `c` and dilation by the reciprocal of `a` of the
unit-mass sinc-squared kernel, for `a > 0`. -/
noncomputable def sincSquaredKernel (a c v : ℝ) : ℝ :=
  (a / (∫ x : ℝ, Real.sinc x ^ 2)) * Real.sinc (a * (v - c)) ^ 2

/-- The properties of a smoothing kernel with the paper's Fourier convention. -/
def IsSmoothingKernel (K : ℝ → ℝ) : Prop :=
  Continuous K ∧ Integrable K ∧ (∀ v, 0 ≤ K v) ∧ (∫ v, K v) = 1 ∧
    ∃ k : ℝ → ℂ, Continuous k ∧ HasCompactSupport k ∧
      ∀ v : ℝ, (K v : ℂ) = ∫ u : ℝ, k u * Complex.exp (Complex.I * (u : ℂ) * v)

namespace HKernelSpecs

def sincSquaredKernelSpec : Prop :=
  ∀ a c : ℝ, 0 < a → IsSmoothingKernel (sincSquaredKernel a c)

def localizedSincSquaredKernelSpec : Prop :=
  ∀ η ε : ℝ, 0 < η → 0 < ε →
    (∃ a : ℝ, 0 < a ∧ IsSmoothingKernel (sincSquaredKernel a (η / 2)) ∧
      (∫ v in (Icc 0 η)ᶜ, sincSquaredKernel a (η / 2) v) < ε) ∧
    (∃ a : ℝ, 0 < a ∧ IsSmoothingKernel (sincSquaredKernel a (-η / 2)) ∧
      (∫ v in (Icc (-η) 0)ᶜ, sincSquaredKernel a (-η / 2) v) < ε)

end HKernelSpecs
end ArithmeticShiftLaws
