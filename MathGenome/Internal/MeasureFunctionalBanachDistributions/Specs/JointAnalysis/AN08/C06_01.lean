import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_02
import Mathlib.Analysis.Normed.Module.Completion

open scoped TensorProduct
open UniformSpace
noncomputable section
namespace JointAnalysis.AN08.C06_01Spec
open AN07.TensorTopologySpec AN07.D03_01Spec

universe u v w
-- The formulas and canonical maps work even before completing the factors.
def formulaType := ∀ {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y], X ⊗[𝕜] Y → ℝ

def piValue : formulaType :=
  fun {𝕜 X Y} _ _ _ _ _ => projectiveValue (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y)

def epsValue : formulaType :=
  fun {𝕜 X Y} _ _ _ _ _ => injectiveValue (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y)

def evaluation : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] (t : X ⊗[𝕜] Y)
    (n : ℕ) (x : Fin n → X) (y : Fin n → Y), (∑ i, x i ⊗ₜ[𝕜] y i) = t →
    (∀ (f : X →L[𝕜] 𝕜) (g : Y →L[𝕜] 𝕜),
      productEvalValue f g t = ∑ i, f (x i) * g (y i)) ∧
    epsValue t = sSup {r : ℝ | ∃ (f : X →L[𝕜] 𝕜), ‖f‖ ≤ 1 ∧
      ∃ (g : Y →L[𝕜] 𝕜), ‖g‖ ≤ 1 ∧ ‖∑ i, f (x i) * g (y i)‖ = r}

-- The implicit uniformity is supplied by AN07-D03-02 in the implementation.
def completedType := ∀ (b : Bool) (𝕜 : Type u) (X : Type v) (Y : Type w)
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [UniformSpace (Space b 𝕜 X Y)], Type (max v w)

abbrev completedValue : completedType :=
  fun b 𝕜 X Y _ _ _ _ _ _ => Completion (Space b 𝕜 X Y)

-- Pin the uniformity to the norm formula and the AN07 topology simultaneously.
def canonical : Prop :=
  ∀ (b : Bool) (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y],
    letI : Norm (Space b 𝕜 X Y) :=
      ⟨value b 𝕜 X Y (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y)⟩
    ∃ (c : NormedSpace.Core 𝕜 (Space b 𝕜 X Y))
      (h : topology b 𝕜 X Y =
        (PseudoEMetricSpace.ofSeminormedSpaceCore c.toCore).toUniformSpace.toTopologicalSpace),
      letI := NormedAddCommGroup.ofCoreReplaceTopology c h
      letI : NormedSpace 𝕜 (Space b 𝕜 X Y) := ⟨fun a x => (c.norm_smul a x).le⟩
      let j : Space b 𝕜 X Y →ₗᵢ[𝕜] completedValue b 𝕜 X Y := Completion.toComplₗᵢ
      DenseRange j ∧ ∀ t : X ⊗[𝕜] Y, ‖j t‖ = if b then piValue t else epsValue t

end JointAnalysis.AN08.C06_01Spec
