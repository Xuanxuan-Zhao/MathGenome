import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_04
import Mathlib.LinearAlgebra.TensorProduct.Map

open scoped TensorProduct
open UniformSpace
namespace JointAnalysis.AN08.PiQuotientSpec
open AN07.TensorTopologySpec

def statement : Prop :=
  ∀ (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
    (M : Submodule 𝕜 X) (N : Submodule 𝕜 Y) [IsClosed (M : Set X)] [IsClosed (N : Set Y)],
    letI : Norm (Space true 𝕜 X Y) := ⟨C06_01Spec.piValue⟩
    letI : Norm (Space true 𝕜 (X ⧸ M) (Y ⧸ N)) := ⟨C06_01Spec.piValue⟩
    ∃ (c : NormedSpace.Core 𝕜 (Space true 𝕜 X Y))
      (h : topology true 𝕜 X Y =
        (PseudoEMetricSpace.ofSeminormedSpaceCore c.toCore).toUniformSpace.toTopologicalSpace)
      (d : NormedSpace.Core 𝕜 (Space true 𝕜 (X ⧸ M) (Y ⧸ N)))
      (k : topology true 𝕜 (X ⧸ M) (Y ⧸ N) =
        (PseudoEMetricSpace.ofSeminormedSpaceCore d.toCore).toUniformSpace.toTopologicalSpace),
      letI := NormedAddCommGroup.ofCoreReplaceTopology c h
      letI : NormedSpace 𝕜 (Space true 𝕜 X Y) := ⟨fun a x => (c.norm_smul a x).le⟩
      letI := NormedAddCommGroup.ofCoreReplaceTopology d k
      letI : NormedSpace 𝕜 (Space true 𝕜 (X ⧸ M) (Y ⧸ N)) := ⟨fun a x => (d.norm_smul a x).le⟩
      let i : Space true 𝕜 X Y →ₗᵢ[𝕜] Completion (Space true 𝕜 X Y) := Completion.toComplₗᵢ
      let S : Submodule 𝕜 (Space true 𝕜 X Y) :=
        LinearMap.range (LinearMap.rTensor Y M.subtype) ⊔
        LinearMap.range (LinearMap.lTensor X N.subtype)
      let L := (S.map i.toLinearMap).topologicalClosure
      let j : Space true 𝕜 (X ⧸ M) (Y ⧸ N) →ₗᵢ[𝕜] Completion (Space true 𝕜 (X ⧸ M) (Y ⧸ N)) := Completion.toComplₗᵢ
      ∃ U : (Completion (Space true 𝕜 X Y) ⧸ L) ≃ₗᵢ[𝕜]
          Completion (Space true 𝕜 (X ⧸ M) (Y ⧸ N)),
        ∀ t : X ⊗[𝕜] Y, U (L.mkQ (i t)) =
          j (TensorProduct.map M.mkQ N.mkQ t)

end JointAnalysis.AN08.PiQuotientSpec
