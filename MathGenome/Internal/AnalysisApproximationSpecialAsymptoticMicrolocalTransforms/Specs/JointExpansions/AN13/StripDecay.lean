import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Periodic

namespace Specs.JointExpansions.AN13
open Periodic

def stripDecay : Prop :=
  ∀ (f : C(Periodic.Circle, ℂ)) (F : ℂ → ℂ) (ρ M : ℝ), 0 < ρ →
    (∀ x : ℝ, F x = f x) →
    DifferentiableOn ℂ F {z | |z.im| ≤ ρ} →
    (∀ z : ℂ, |z.im| ≤ ρ → F (z + ↑(2 * Real.pi)) = F z) →
    (∀ z : ℂ, |z.im| = ρ → ‖F z‖ ≤ M) →
    (∀ k : ℤ, ‖coefficient f k‖ ≤ M * Real.exp (-ρ * |(k : ℝ)|)) ∧
    Summable (fun k : ℤ => ‖coefficient f k‖) ∧
    ∀ x : Periodic.Circle, HasSum (fun k : ℤ => coefficient f k * mode k x) (f x)

end Specs.JointExpansions.AN13
