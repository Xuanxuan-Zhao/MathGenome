import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

open Complex Filter MeasureTheory
open scoped Topology Real

namespace Specs.JointExpansions.AN15

def gaussianFourier : Prop :=
  ∀ (z : ℂ), 0 < z.re → ∀ ξ : ℝ,
    Integrable (fun x : ℝ => exp (-z * x ^ 2 / 2) * exp (I * ξ * x)) ∧
    (∫ x : ℝ, exp (-z * x ^ 2 / 2) * exp (I * ξ * x)) =
      (Real.sqrt (2 * π) : ℂ) * z ^ (-(1 / 2) : ℂ) *
        exp (-(ξ : ℂ) ^ 2 / (2 * z))

def gaussianBranch : Prop :=
  DifferentiableOn ℂ (fun z : ℂ => z ^ (-(1 / 2) : ℂ)) {z | 0 < z.re} ∧
    ∀ r : ℝ, 0 < r → (r : ℂ) ^ (-(1 / 2) : ℂ) = ↑((Real.sqrt r)⁻¹)

def gaussianBoundary : Prop :=
  ∀ h : ℝ, h ≠ 0 → ∀ l : ℝ, 0 < l →
    Tendsto (fun ε : ℝ => ((ε : ℂ) - I * l * h) ^ (-(1 / 2) : ℂ))
      (𝓝[>] 0) (𝓝 (((l * |h|) ^ (-(1 / 2) : ℝ) : ℝ) *
        exp (I * π * Real.sign h / 4)))

end Specs.JointExpansions.AN15
