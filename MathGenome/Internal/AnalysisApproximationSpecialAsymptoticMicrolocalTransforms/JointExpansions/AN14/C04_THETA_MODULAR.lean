import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ThetaSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_COMPLEX_GAUSSIAN

open Complex
open scoped Real
namespace JointExpansions.AN14

theorem theta3_modular :
  ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    theta3 τ z = (-I * τ) ^ (-(1 / 2) : ℂ) * exp (-I * z ^ 2 / (π * τ)) *
      theta3 (-1 / τ) (z / τ) := by
  intro τ hτ z
  have ht : τ ≠ 0 := by intro e; simp [e] at hτ
  rw [theta3_jacobi, theta3_jacobi, jacobiTheta₂_functional_equation,
    cpow_neg, one_div, div_right_comm z (π : ℂ) τ]
  have he : -(π : ℂ) * I * (z / π) ^ 2 / τ = -I * z ^ 2 / (π * τ) := by
    field_simp
    <;> ring
  rw [he]

theorem theta3_modular_branch :
  ∀ τ : ℂ, 0 < τ.im →
    0 < (-I * τ).re ∧
    DifferentiableAt ℂ (fun w : ℂ => w ^ (-(1 / 2) : ℂ)) (-I * τ) ∧
    (∀ r : ℝ, -I * τ = (r : ℂ) →
      (-I * τ) ^ (-(1 / 2) : ℂ) = ↑((Real.sqrt r)⁻¹)) := by
  intro τ hτ
  have hp : 0 < (-I * τ).re := by simpa using hτ
  obtain ⟨hd, hr⟩ := JointExpansions.AN15.gaussianBranch
  refine ⟨hp, hd.differentiableAt (IsOpen.mem_nhds
    (isOpen_lt continuous_const continuous_re) hp), ?_⟩
  intro r e
  rw [e] at hp ⊢
  exact hr r (by simpa using hp)

end JointExpansions.AN14
