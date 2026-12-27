import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace JointAnalysis.AN08.Spec
universe u v

/-- AN08-C05-LOCAL-REFLEXIVITY. The intersection condition uses the canonical embedding. -/
def localReflexivity : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X]
    (E : Submodule 𝕜 ((X →L[𝕜] 𝕜) →L[𝕜] 𝕜)) (F : Submodule 𝕜 (X →L[𝕜] 𝕜))
    [Module.Finite 𝕜 E] [Module.Finite 𝕜 F]
    (ε : ℝ), 0 < ε → ε < 1 →
      ∃ T : E →ₗ[𝕜] X,
        (∀ z : E, (1 - ε) * ‖z.val‖ ≤ ‖T z‖ ∧ ‖T z‖ ≤ (1 + ε) * ‖z.val‖) ∧
        (∀ z : E, ∀ x : X, z.val = NormedSpace.inclusionInDoubleDual 𝕜 X x → T z = x) ∧
        (∀ z : E, ∀ f : F, f.val (T z) = z.val f.val)

end JointAnalysis.AN08.Spec
