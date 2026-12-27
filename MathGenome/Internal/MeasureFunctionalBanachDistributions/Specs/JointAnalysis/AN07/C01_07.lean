import Mathlib.Analysis.InnerProductSpace.LinearMap

open scoped InnerProductSpace

namespace JointAnalysis.AN07.C01_07.Spec

universe u v

def FunctionalRepresentation : Prop :=
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (f : H →L[𝕜] 𝕜),
    ∃ h : H, (∀ x, f x = ⟪h, x⟫_𝕜) ∧ ‖f‖ = ‖h‖ ∧
      ∀ k : H, (∀ x, f x = ⟪k, x⟫_𝕜) → k = h

def FormRepresentation : Prop :=
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (a : H →ₗ⋆[𝕜] H →ₗ[𝕜] 𝕜),
    (∃ C : ℝ, ∀ x y, ‖a x y‖ ≤ C * ‖x‖ * ‖y‖) →
    ∃ A : H →L[𝕜] H, (∀ x y, a x y = ⟪x, A y⟫_𝕜) ∧
      ‖A‖ = sSup {r : ℝ | ∃ x y : H, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ‖a x y‖ = r} ∧
      ∀ B : H →L[𝕜] H, (∀ x y, a x y = ⟪x, B y⟫_𝕜) → B = A

end JointAnalysis.AN07.C01_07.Spec
