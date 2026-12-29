import Mathlib.Analysis.RCLike.Basic

namespace Specs.FourVolumes.AN01

def uniformAlgebra : Prop :=
  ∀ {X : Type*} [MetricSpace X] {E : Set X} {K : Type*} [RCLike K]
    (f g : E → K), UniformContinuous f → UniformContinuous g →
    (∀ A B : ℝ, (∀ x, ‖f x‖ ≤ A) → (∀ x, ‖g x‖ ≤ B) →
      UniformContinuous (fun x => f x * g x) ∧
      ∀ x y, ‖f x * g x - f y * g y‖ ≤ A * ‖g x - g y‖ + B * ‖f x - f y‖) ∧
    (∀ m : ℝ, 0 < m → (∀ x, m ≤ ‖g x‖) →
      UniformContinuous (fun x => 1 / g x) ∧
      (∀ x y, ‖1 / g x - 1 / g y‖ ≤ (m ^ 2)⁻¹ * ‖g x - g y‖) ∧
      ((∃ A : ℝ, ∀ x, ‖f x‖ ≤ A) → UniformContinuous (fun x => f x / g x)))

end Specs.FourVolumes.AN01
