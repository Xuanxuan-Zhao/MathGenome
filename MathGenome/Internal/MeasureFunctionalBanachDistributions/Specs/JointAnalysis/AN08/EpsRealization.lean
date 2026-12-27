import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorEvaluation

open scoped TensorProduct
open UniformSpace
noncomputable section
namespace JointAnalysis.AN08.EpsRealizationSpec
open AN07.TensorTopologySpec AN07.TensorEvaluationSpec AN07.D03_01Spec C06_01Spec

abbrev Ball (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :=
  Disk (normSeminorm 𝕜 X)

def realization : Prop :=
  ∀ (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y],
    letI : Norm (Space false 𝕜 X Y) := ⟨epsValue⟩
    ∃ (c : NormedSpace.Core 𝕜 (Space false 𝕜 X Y))
      (h : topology false 𝕜 X Y =
        (PseudoEMetricSpace.ofSeminormedSpaceCore c.toCore).toUniformSpace.toTopologicalSpace),
      letI := NormedAddCommGroup.ofCoreReplaceTopology c h
      letI : NormedSpace 𝕜 (Space false 𝕜 X Y) := ⟨fun a x => (c.norm_smul a x).le⟩
      let j : Space false 𝕜 X Y →ₗᵢ[𝕜] completedValue false 𝕜 X Y := Completion.toComplₗᵢ
      ∃ _inst : CompactSpace (Ball 𝕜 X × Ball 𝕜 Y),
      ∃ T : completedValue false 𝕜 X Y →ₗᵢ[𝕜] C(Ball 𝕜 X × Ball 𝕜 Y, 𝕜),
        (∀ (u : X ⊗[𝕜] Y) z, T (j u) z =
          productEvalValue z.1.val.toStrongDual z.2.val.toStrongDual u) ∧
        Set.range T = closure (↑(Submodule.span 𝕜
          {f : C(Ball 𝕜 X × Ball 𝕜 Y, 𝕜) | ∃ (x : X) (y : Y),
            ∀ z, f z = z.1.val x * z.2.val y}) : Set _)

def inclusions : Prop :=
  ∀ (𝕜 X Y U V : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [NormedSpace 𝕜 U] [NormedSpace 𝕜 V]
    (A : X →ₗᵢ[𝕜] U) (B : Y →ₗᵢ[𝕜] V),
    letI : Norm (Space false 𝕜 X Y) := ⟨epsValue⟩
    letI : Norm (Space false 𝕜 U V) := ⟨epsValue⟩
    ∃ (c : NormedSpace.Core 𝕜 (Space false 𝕜 X Y))
      (h : topology false 𝕜 X Y =
        (PseudoEMetricSpace.ofSeminormedSpaceCore c.toCore).toUniformSpace.toTopologicalSpace)
      (d : NormedSpace.Core 𝕜 (Space false 𝕜 U V))
      (k : topology false 𝕜 U V =
        (PseudoEMetricSpace.ofSeminormedSpaceCore d.toCore).toUniformSpace.toTopologicalSpace),
      letI := NormedAddCommGroup.ofCoreReplaceTopology c h
      letI : NormedSpace 𝕜 (Space false 𝕜 X Y) := ⟨fun a x => (c.norm_smul a x).le⟩
      letI := NormedAddCommGroup.ofCoreReplaceTopology d k
      letI : NormedSpace 𝕜 (Space false 𝕜 U V) := ⟨fun a x => (d.norm_smul a x).le⟩
      let j : Space false 𝕜 X Y →ₗᵢ[𝕜] completedValue false 𝕜 X Y := Completion.toComplₗᵢ
      let i : Space false 𝕜 U V →ₗᵢ[𝕜] completedValue false 𝕜 U V := Completion.toComplₗᵢ
      ∃ T : completedValue false 𝕜 X Y →ₗᵢ[𝕜] completedValue false 𝕜 U V,
        ∀ u : X ⊗[𝕜] Y, T (j u) = i (TensorProduct.map A.toLinearMap B.toLinearMap u)

end JointAnalysis.AN08.EpsRealizationSpec
