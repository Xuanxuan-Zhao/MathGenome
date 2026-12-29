import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ThetaSeries

open Complex
open scoped Real
namespace JointExpansions.AN14.Specs

def theta3_modular : Prop :=
  ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    theta3 τ z = (-I * τ) ^ (-(1 / 2) : ℂ) * exp (-I * z ^ 2 / (π * τ)) *
      theta3 (-1 / τ) (z / τ)

def theta3_modular_branch : Prop :=
  ∀ τ : ℂ, 0 < τ.im →
    0 < (-I * τ).re ∧
    DifferentiableAt ℂ (fun w : ℂ => w ^ (-(1 / 2) : ℂ)) (-I * τ) ∧
    (∀ r : ℝ, -I * τ = (r : ℂ) →
      (-I * τ) ^ (-(1 / 2) : ℂ) = ↑((Real.sqrt r)⁻¹))

end JointExpansions.AN14.Specs
