import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Periodic

open MeasureTheory
namespace Specs.JointExpansions.AN13.DirichletLower
open Periodic

def dirichletLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    Continuous (dirichletKernel n) ∧
    (∀ x, ((dirichletKernel n x).re : ℂ) = dirichletKernel n x) ∧
    (∀ x, dirichletKernel n (-x) = dirichletKernel n x) ∧
    dirichletKernel n 0 = (2 * n + 1 : ℂ) ∧
    (∀ t : ℝ, -Real.pi ≤ t → t ≤ Real.pi → t ≠ 0 →
      dirichletKernel n (t : Periodic.Circle) =
        ((Real.sin (((n : ℝ) + 1 / 2) * t) / Real.sin (t / 2) : ℝ) : ℂ)) ∧
    (∀ f : Periodic.Circle → ℂ, Integrable f haar → ∀ x,
      partialSum n f x = convolution f (dirichletKernel n) x) ∧
    ∃ S : C(Periodic.Circle, ℝ) →L[ℝ] C(Periodic.Circle, ℝ),
      (∀ (f : C(Periodic.Circle, ℝ)) x, (S f x : ℂ) = partialSum n (fun y => (f y : ℂ)) x) ∧
      ‖S‖ = (∫ x, ‖dirichletKernel n x‖ ∂haar) ∧
      c * Real.log ((n : ℝ) + 1) ≤ ‖S‖

end Specs.JointExpansions.AN13.DirichletLower
