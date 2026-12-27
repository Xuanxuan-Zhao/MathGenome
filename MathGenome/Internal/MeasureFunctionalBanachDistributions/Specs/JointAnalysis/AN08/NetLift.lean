import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace JointAnalysis.AN08.Spec
universe u v

def netLift : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X]
    (E : Submodule 𝕜 ((X →L[𝕜] 𝕜) →L[𝕜] 𝕜)) (F : Submodule 𝕜 (X →L[𝕜] 𝕜))
    [Module.Finite 𝕜 E] [Module.Finite 𝕜 F]
    (N : ℕ) (ξ : Fin N → E), (∀ j, ‖(ξ j).val‖ = 1) →
    Submodule.span 𝕜 (Set.range ξ) = ⊤ →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ T : E →ₗ[𝕜] X,
        (∀ z : E, ∀ x : X, z.val = NormedSpace.inclusionInDoubleDual 𝕜 X x → T z = x) ∧
        (∀ z : E, ∀ f : F, f.val (T z) = z.val f.val) ∧
        (∀ j, 1 - δ ≤ ‖T (ξ j)‖ ∧ ‖T (ξ j)‖ ≤ 1 + δ)

end JointAnalysis.AN08.Spec
