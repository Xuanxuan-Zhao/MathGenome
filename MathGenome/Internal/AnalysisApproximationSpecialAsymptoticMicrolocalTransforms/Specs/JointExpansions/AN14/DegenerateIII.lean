import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_EQUATIONS
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve

/-- Every lift to the coordinate t = 2 log x. The entire reciprocal
satisfies both equations everywhere, including at stationary points. -/
def Spec.degenerateIII : Prop :=
  ∀ (p : Parameters) (a : ℂ) (y : ℂ → ℂ), p.β = 0 → p.δ = 0 →
    RegularAt .III p a y → ∀ b : ℂ, Complex.exp (b/2) = a →
    let w := fun t : ℂ => Complex.exp (t/2) * y (Complex.exp (t/2))
    ∃ (J : ℂ) (u : ℂ → ℂ),
      (∀ᶠ t in 𝓝 b, J = (deriv w t / w t)^2 - p.α * w t / 2 - p.γ * w t ^ 2 / 4) ∧
      (∀ᶠ t in 𝓝 b, u t = 1 / w t) ∧ Differentiable ℂ u ∧
      (∀ t, deriv u t ^ 2 = J * u t ^ 2 + p.α * u t / 2 + p.γ / 4) ∧
      (∀ t, deriv (deriv u) t = J * u t + p.α / 4) ∧
      Meromorphic (fun t : ℂ => 1 / (Complex.exp (t/2) * u t)) ∧
      (∀ᶠ t in 𝓝 b, 1 / (Complex.exp (t/2) * u t) = y (Complex.exp (t/2)))

end JointExpansions.AN14.Painleve
