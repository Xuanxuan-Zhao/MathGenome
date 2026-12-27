import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_11
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearTensorBound
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.LCSCompletion

namespace JointAnalysis.AN07.D01_11
open TensorTopologySpec TensorTopology UniformSpace

section
variable {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X] [AddCommGroup Y]
    [Module 𝕜 X] [Module 𝕜 Y]

private theorem completion_leftInverse [UniformSpace X] [UniformSpace Y]
    [IsUniformAddGroup X] [IsUniformAddGroup Y]
    [UniformContinuousConstSMul 𝕜 X] [UniformContinuousConstSMul 𝕜 Y]
    (e : X ≃L[𝕜] Y) :
    Function.LeftInverse e.symm.toContinuousLinearMap.completion
      e.toContinuousLinearMap.completion := by
  intro x
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq (e.symm.toContinuousLinearMap.completion.continuous.comp
      e.toContinuousLinearMap.completion.continuous) continuous_id
  | ih x => simp

theorem extends_equiv [TopologicalSpace X] [TopologicalSpace Y]
    [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]
    [ContinuousSMul 𝕜 X] [ContinuousSMul 𝕜 Y] (e : X ≃L[𝕜] Y) :
    Spec.Extends e := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  let := IsTopologicalAddGroup.rightUniformSpace X
  let := IsTopologicalAddGroup.rightUniformSpace Y
  let : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  let : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  let := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 X
  let := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 Y
  exact ⟨ContinuousLinearEquiv.equivOfInverse e.toContinuousLinearMap.completion
    e.symm.toContinuousLinearMap.completion (completion_leftInverse e)
    (completion_leftInverse e.symm), e.toContinuousLinearMap.completion_apply_coe⟩
end

theorem identification : Spec.Identification := by
  classical
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨H, hn⟩ := h
  have hp := withFamily true 𝕜 E F
  have hi := withFamily false 𝕜 E F
  let := hp.isTopologicalAddGroup
  let := hi.isTopologicalAddGroup
  let := hp.continuousSMul
  let := hi.continuousSMul
  let e : Space true 𝕜 E F ≃ₗ[𝕜] Space false 𝕜 E F :=
    LinearEquiv.refl 𝕜 (Space true 𝕜 E F)
  have forward : Continuous e := by
    apply WithSeminorms.continuous_of_isBounded hp hi e.toLinearMap
    apply Seminorm.IsBounded.of_real
    intro i
    refine ⟨{i}, 1, fun u => ?_⟩
    rw [Finset.sup_singleton, one_mul, family_apply, family_apply]
    exact TensorEstimates.injective_le_projective i.1.val i.2.val u
  have backward : Continuous e.symm := by
    apply WithSeminorms.continuous_of_isBounded hi hp e.symm.toLinearMap
    apply Seminorm.IsBounded.of_real
    rintro ⟨⟨p,hp'⟩,⟨s,hs⟩⟩
    obtain ⟨q,hq,hpq,T,ht,_,φ,a,ha⟩ := hn p hp'
    refine ⟨{(⟨q,hq⟩,⟨s,hs⟩)}, Specs.JointAnalysis.AN07.nuclearCost φ a, fun u => ?_⟩
    rw [Finset.sup_singleton, family_apply, family_apply]
    exact NuclearTensorBound.bound H p q s hp' hq hs hpq T ht φ a ha u
  let f : Space true 𝕜 E F ≃L[𝕜] Space false 𝕜 E F :=
    { e with continuous_toFun := forward, continuous_invFun := backward }
  exact ⟨f, fun _ => rfl, extends_equiv f⟩

end JointAnalysis.AN07.D01_11
