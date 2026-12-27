import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear

namespace JointAnalysis.AN07.BilinearCompletion.Spec

universe u v w a b

/-- The bilinear extension step in AN07-D03-04, for arbitrary dense linear
isometries, in particular the two completion embeddings. -/
def Extension : Prop :=
  ∀ (𝕜 : Type u) (V : Type v) (W : Type w) (X : Type a) (Y : Type b)
    [RCLike 𝕜] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 V] [NormedSpace 𝕜 W] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
    (i : V →ₗᵢ[𝕜] X) (j : W →ₗᵢ[𝕜] Y), DenseRange i → DenseRange j →
    ∀ B : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜, (∀ v w, ‖B v w‖ ≤ ‖v‖ * ‖w‖) →
    ∃ A : X →L[𝕜] Y →L[𝕜] 𝕜, (∀ v w, A (i v) (j w) = B v w) ∧
      ∀ x y, ‖A x y‖ ≤ ‖x‖ * ‖y‖

end JointAnalysis.AN07.BilinearCompletion.Spec
