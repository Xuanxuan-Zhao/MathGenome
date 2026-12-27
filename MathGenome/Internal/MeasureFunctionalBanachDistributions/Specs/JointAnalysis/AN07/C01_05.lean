import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear

namespace JointAnalysis.AN07.C01_05.Spec

universe u v w z

def DualComplete : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    CompleteSpace (E →L[𝕜] 𝕜)

def Evaluation : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : E),
    let ev : (E →L[𝕜] 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.apply 𝕜 𝕜 x
    (∀ f, ev f = f x) ∧ ‖ev‖ ≤ ‖x‖

def Transpose : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) (F : Type w) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F),
    let T' : (F →L[𝕜] 𝕜) →L[𝕜] (E →L[𝕜] 𝕜) := (ContinuousLinearMap.compL 𝕜 E F 𝕜).flip T
    (∀ f, T' f = f.comp T) ∧ ‖T'‖ ≤ ‖T‖

def TransposeComp : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) (F : Type w) (G : Type z) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
    (S : F →L[𝕜] G) (T : E →L[𝕜] F),
    (ContinuousLinearMap.compL 𝕜 E G 𝕜).flip (S.comp T) =
      ((ContinuousLinearMap.compL 𝕜 E F 𝕜).flip T).comp
        ((ContinuousLinearMap.compL 𝕜 F G 𝕜).flip S)

end JointAnalysis.AN07.C01_05.Spec
