import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.CompletionQuotient
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_08

open Topology UniformSpace
namespace JointAnalysis.AN07.D03_08
open TensorTopologySpec TensorTopology D03_08Spec

section
variable {𝕜 A B : Type*} [RCLike 𝕜]
  [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [ContinuousSMul 𝕜 A]
  [AddCommGroup B] [Module 𝕜 B] [TopologicalSpace B]
  [IsTopologicalAddGroup B] [ContinuousSMul 𝕜 B]

private theorem completeEmbedding [T2Space B] (f : A →ₗ[𝕜] B) (hf : IsEmbedding f) :
    CompletedEmbedding f := by
  have := hf.t2Space
  let := IsTopologicalAddGroup.rightUniformSpace A
  let := IsTopologicalAddGroup.rightUniformSpace B
  let : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  let : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  let := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 A
  let := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 B
  let g : A →L[𝕜] B := ⟨f,hf.continuous⟩
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    g.completion, LCSCompletion.embedding 𝕜 A B g hf⟩

private theorem compareQuotient [T2Space A] (Q : A →ₗ[𝕜] B)
    (hk : IsClosed (LinearMap.ker Q : Set A))
    (e : (A ⧸ LinearMap.ker Q) ≃L[𝕜] B)
    (he : ∀ x, e ((LinearMap.ker Q).mkQ x) = Q x) : Compare Q := by
  let := IsTopologicalAddGroup.rightUniformSpace A
  let : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  let := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 A
  let i : A →L[𝕜] Completion A := Completion.toComplL
  let K := LinearMap.ker Q
  let L := (K.map i.toLinearMap).topologicalClosure
  obtain ⟨hs,f,hf,hi,hd,ha⟩ := CompletionQuotient.comparison 𝕜 A K hk
  have : T2Space (Completion A ⧸ L) :=
    (C02_04.hausdorff L).mpr (K.map i.toLinearMap).isClosed_topologicalClosure
  let g := f.comp e.symm.toContinuousLinearMap
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, hs,
    f,hf,hi,hd,ha,g,?_,CompletionQuotient.agreement g
      (hi.comp e.symm.toHomeomorph.isEmbedding)
      (hd.comp e.symm.surjective.denseRange f.continuous)⟩
  intro x
  change f (e.symm (Q x)) = _
  rw [← he x, e.symm_apply_apply]
  exact hf x
end

theorem density : D03_08Spec.density := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ _ _ hE hF tag
  let T := Space tag 𝕜 E F
  have := D03_02.hausdorff tag 𝕜 E F hE hF
  have := (withFamily tag 𝕜 E F).isTopologicalAddGroup
  have := (withFamily tag 𝕜 E F).continuousSMul
  let := IsTopologicalAddGroup.rightUniformSpace T
  let : IsUniformAddGroup T := isUniformAddGroup_of_addCommGroup
  exact ⟨inferInstance, inferInstance, (LCSCompletion.construction 𝕜 T).2.2.2.2⟩

theorem extension : D03_08Spec.extension := by
  intro 𝕜 E F G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hE hF hG b hb
  let T := Space true 𝕜 E F
  have := D03_02.hausdorff true 𝕜 E F hE hF
  have := (withFamily true 𝕜 E F).isTopologicalAddGroup
  have := (withFamily true 𝕜 E F).continuousSMul
  have := hG.1.2
  let := IsTopologicalAddGroup.rightUniformSpace T
  let : IsUniformAddGroup T := isUniformAddGroup_of_addCommGroup
  let f : T →L[𝕜] G := ⟨TensorProduct.lift b, (D03_03.universal hE hF hG b).mp hb⟩
  exact ⟨inferInstance, inferInstance, LCSCompletion.extension 𝕜 T G f⟩

theorem embedding : D03_08Spec.embedding := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ _ _ hE hF M N
  have := D03_02.hausdorff false 𝕜 E F hE hF
  have := (withFamily false 𝕜 E F).isTopologicalAddGroup
  have := (withFamily false 𝕜 E F).continuousSMul
  have := (withFamily false 𝕜 M N).isTopologicalAddGroup
  have := (withFamily false 𝕜 M N).continuousSMul
  exact completeEmbedding _ (D03_06.embedding hE hF M N)

theorem comparison : D03_08Spec.comparison := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ _ _ hE hF M N hM hN
  have := D03_02.hausdorff true 𝕜 E F hE hF
  have := (withFamily true 𝕜 E F).isTopologicalAddGroup
  have := (withFamily true 𝕜 E F).continuousSMul
  have := (withFamily true 𝕜 (E ⧸ M) (F ⧸ N)).isTopologicalAddGroup
  have := (withFamily true 𝕜 (E ⧸ M) (F ⧸ N)).continuousSMul
  obtain ⟨_,hk,e,he⟩ := D03_07.closedQuotients 𝕜 E F hE hF M N hM hN
  exact compareQuotient _ hk e he

end JointAnalysis.AN07.D03_08
