import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_EQUATIONS
import Mathlib.Analysis.Complex.Exponential

open Filter Topology
namespace JointExpansions.AN14.Painleve.Spec

/-- Continuation from any lift of an ordinary germ. The affine equation
holds even for a stationary solution and at zeros of the velocity. -/
def degenerateV : Prop :=
  ∀ (p : Parameters) (a : ℂ) (y : ℂ → ℂ),
    p.γ = 0 → p.δ = 0 → RegularAt .V p (Complex.exp a) y →
    let f := y ∘ Complex.exp
    ∃ (J : ℂ) (u : ℂ → ℂ),
      (∀ᶠ t in 𝓝 a, J = deriv f t ^ 2 / (f t * (f t - 1)^2) -
        2*p.α*f t + 2*p.β/f t ∧ u t = (f t - 1)⁻¹) ∧
      (∀ t, AnalyticAt ℂ u t) ∧
      (∀ t, deriv u t ^ 2 = J*u t*(u t+1) + 2*p.α*(u t+1)^2 - 2*p.β*u t^2) ∧
      (∀ t, deriv (deriv u) t = (J + 2*p.α - 2*p.β)*u t + (J/2 + 2*p.α)) ∧
      (∀ t, MeromorphicAt (fun s => 1 + (u s)⁻¹) t) ∧
      (fun s => 1 + (u s)⁻¹) =ᶠ[𝓝 a] f

end JointExpansions.AN14.Painleve.Spec
