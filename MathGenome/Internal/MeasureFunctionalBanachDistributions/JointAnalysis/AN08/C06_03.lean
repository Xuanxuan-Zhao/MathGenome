import Mathlib.Analysis.Normed.Operator.Extend
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.FiniteRankTensor
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.TensorFunctors

noncomputable section
open scoped TensorProduct
open UniformSpace
namespace JointAnalysis.AN08.C06_03
open AN07 AN07.TensorTopologySpec C06_01 FiniteRankTensor TensorFunctors

section
variable {K E F : Type*} [RCLike K] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace K E] [NormedSpace K F] [CompleteSpace F]

private theorem existsExtension (f : E →ₗᵢ[K] F) (A : Submodule K F)
    (ha : LinearMap.range f.toLinearMap = A) :
    ∃ I : Completion E ≃ₗᵢ[K] A.topologicalClosure, ∀ u : E, (I u).val = f u := by
  have hr : LinearMap.range f.fromCompletion.toLinearMap = A.topologicalClosure := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      change f.fromCompletion z ∈ A.topologicalClosure
      induction z using Completion.induction_on with
      | hp => exact A.isClosed_topologicalClosure.preimage f.fromCompletion.continuous
      | ih u =>
        rw [f.fromCompletion_apply_coe]
        apply A.le_topologicalClosure
        rw [← ha]
        exact ⟨u, rfl⟩
    · change closure (A : Set F) ⊆ Set.range f.fromCompletion
      refine closure_minimal ?_ f.fromCompletion.isometry.isClosedEmbedding.isClosed_range
      rw [← ha]
      rintro _ ⟨u, rfl⟩
      exact ⟨u, f.fromCompletion_apply_coe u⟩
  exact ⟨f.fromCompletion.equivRange.trans (LinearIsometryEquiv.ofEq _ _ hr),
    fun u => f.fromCompletion_apply_coe u⟩
end

variable (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]

def algebraic : Space false 𝕜 (X →L[𝕜] 𝕜) Y →ₗᵢ[𝕜] (X →L[𝕜] Y) where
  toLinearMap := J 𝕜 X Y
  norm_map' := fun u => norm_J u

variable [CompleteSpace Y]

private theorem existsInjectiveJ :
    ∃ I : Injective 𝕜 (X →L[𝕜] 𝕜) Y ≃ₗᵢ[𝕜] approximable 𝕜 X Y,
      ∀ u : (X →L[𝕜] 𝕜) ⊗[𝕜] Y, (I (inclusion false 𝕜 (X →L[𝕜] 𝕜) Y u)).val = J 𝕜 X Y u := by
  obtain ⟨I, hI⟩ := @existsExtension 𝕜 (Space false 𝕜 (X →L[𝕜] 𝕜) Y) (X →L[𝕜] Y)
    _ _ _ (D03_02.tensorNormedSpace false 𝕜 (X →L[𝕜] 𝕜) Y) _ _
    (algebraic 𝕜 X Y) (finiteRank 𝕜 X Y) (range_J (𝕜 := 𝕜) (X := X) (Y := Y))
  exact ⟨I, fun u => hI u⟩

def injectiveJ : Injective 𝕜 (X →L[𝕜] 𝕜) Y ≃ₗᵢ[𝕜] approximable 𝕜 X Y :=
  (existsInjectiveJ 𝕜 X Y).choose

theorem injectiveJ_inclusion (u : (X →L[𝕜] 𝕜) ⊗[𝕜] Y) :
    (injectiveJ 𝕜 X Y (inclusion false 𝕜 (X →L[𝕜] 𝕜) Y u)).val = J 𝕜 X Y u :=
  (existsInjectiveJ 𝕜 X Y).choose_spec u

def projectiveJ : Projective 𝕜 (X →L[𝕜] 𝕜) Y →L[𝕜] approximable 𝕜 X Y :=
  (injectiveJ 𝕜 X Y).toLinearIsometry.toContinuousLinearMap.comp
    (comparison 𝕜 (X →L[𝕜] 𝕜) Y)

theorem projectiveJ_bound (z : Projective 𝕜 (X →L[𝕜] 𝕜) Y) :
    ‖projectiveJ 𝕜 X Y z‖ ≤ ‖z‖ := by
  let P := comparison 𝕜 (X →L[𝕜] 𝕜) Y
  change ‖injectiveJ 𝕜 X Y (P z)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (P.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _)
    (norm_comparison_le 𝕜 (X →L[𝕜] 𝕜) Y))

theorem projectiveJ_inclusion (u : (X →L[𝕜] 𝕜) ⊗[𝕜] Y) :
    (projectiveJ 𝕜 X Y (inclusion true 𝕜 (X →L[𝕜] 𝕜) Y u)).val = J 𝕜 X Y u := by
  unfold projectiveJ
  rw [ContinuousLinearMap.comp_apply, comparison_inclusion 𝕜 (X →L[𝕜] 𝕜) Y u]
  exact injectiveJ_inclusion 𝕜 X Y u

theorem identification : C06_03Spec.identification := by
  refine ⟨FiniteRankTensor.identification, ?_⟩
  intro K E F _ _ _ _ _ _ _
  exact ⟨fun b => D03_02.tensorCore b K (E →L[K] K) F,
    fun b => D03_02.tensorTopology_eq b K (E →L[K] K) F,
    injectiveJ K E F, projectiveJ K E F, projectiveJ_bound K E F,
    fun u => ⟨injectiveJ_inclusion K E F u, projectiveJ_inclusion K E F u⟩⟩

end JointAnalysis.AN08.C06_03
