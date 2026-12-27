import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_01
import Mathlib.Analysis.Normed.Module.Completion

namespace JointAnalysis.AN07.C01_02.Spec

universe u v w z

def Subspaces : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (M : Submodule 𝕜 E),
    (CompleteSpace M → IsClosed (M : Set E)) ∧
    (CompleteSpace E → IsClosed (M : Set E) → CompleteSpace M)

def CompletionEmbedding : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    let i : E →ₗᵢ[𝕜] UniformSpace.Completion E := UniformSpace.Completion.toComplₗᵢ
    CompleteSpace (UniformSpace.Completion E) ∧ DenseRange i ∧ Isometry i ∧ Function.Injective i

def Extension : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) (H : Type w) (F : Type z) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup H] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 H] [NormedSpace 𝕜 F] [CompleteSpace F]
    (i : E →ₗᵢ[𝕜] H), DenseRange i → ∀ T : E →L[𝕜] F,
    ∃ S : H →L[𝕜] F, S.comp i.toContinuousLinearMap = T ∧ ‖S‖ = ‖T‖ ∧
      ∀ R : H →L[𝕜] F, R.comp i.toContinuousLinearMap = T → R = S

def CompletionUniqueness : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) (H : Type w) (G : Type z) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup H] [NormedAddCommGroup G]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 H] [NormedSpace 𝕜 G] [CompleteSpace H] [CompleteSpace G]
    (i : E →ₗᵢ[𝕜] H) (j : E →ₗᵢ[𝕜] G), DenseRange i → DenseRange j →
    ∃! U : H ≃ₗᵢ[𝕜] G, ∀ x, U (i x) = j x

end JointAnalysis.AN07.C01_02.Spec
