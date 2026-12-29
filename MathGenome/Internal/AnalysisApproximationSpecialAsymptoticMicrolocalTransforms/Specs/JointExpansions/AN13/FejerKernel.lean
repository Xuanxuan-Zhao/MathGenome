import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Periodic

noncomputable section
open MeasureTheory Filter Topology

namespace Specs.JointExpansions.AN13.FejerKernel
open Specs.JointExpansions.AN13.Periodic
local notation "𝕋" => Periodic.Circle

def kernel (n : ℕ) (x : 𝕋) : ℂ :=
  ((n + 1 : ℝ)⁻¹ * ‖∑ j ∈ Finset.range (n + 1), mode j x‖ ^ 2 : ℝ)

def mean (n : ℕ) (f : 𝕋 → ℂ) (x : 𝕋) : ℂ :=
  (n + 1 : ℂ)⁻¹ * ∑ j ∈ Finset.range (n + 1), partialSum j f x

def kernelType := ℕ → 𝕋 → ℂ
def meanType := ℕ → (𝕋 → ℂ) → 𝕋 → ℂ

def angular : Prop := ∀ (n : ℕ) (t : ℝ),
  kernel n (t : 𝕋) = ((1 / (n + 1 : ℝ) * ‖∑ j ∈ Finset.range (n + 1),
    Complex.exp (Complex.I * (j : ℂ) * t)‖ ^ 2 : ℝ) : ℂ)

def nonnegative : Prop := ∀ n x, (kernel n x).im = 0 ∧ 0 ≤ (kernel n x).re

def mass : Prop := ∀ n, (∫ x, kernel n x ∂haar) = 1

def expansion : Prop := ∀ n x, kernel n x = ∑ k ∈ frequencies n,
  ((1 - (k.natAbs : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ) * mode k x

def coefficients : Prop := ∀ n k, coefficient (kernel n) k =
  (max 0 (1 - (k.natAbs : ℝ) / (n + 1 : ℝ)) : ℝ)

def convolution_eq : Prop := ∀ (f : 𝕋 → ℂ), Integrable f haar → ∀ n x,
  Integrable (fun y => f (x - y) * kernel n y) haar ∧
  mean n f x = convolution f (kernel n) x

def concentration : Prop := ∀ δ : ℝ, 0 < δ → δ < Real.pi →
  Tendsto (fun n => ∫ x in {x : 𝕋 | δ ≤ dist x 0}, (kernel n x).re ∂haar) atTop (𝓝 0)

def pointwise : Prop := ∀ (f : 𝕋 → ℂ), Integrable f haar → ∀ x, ContinuousAt f x →
  Tendsto (fun n => mean n f x) atTop (𝓝 (f x))

end Specs.JointExpansions.AN13.FejerKernel
