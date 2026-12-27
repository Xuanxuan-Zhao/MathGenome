import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C03_03
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Topology.UniformSpace.Pi

open ExpandedFA.P1 TopologicalSpace

namespace JointAnalysis.AN07.C03_03

private theorem translationCompleteOfUniform (X : Type*) [AddCommGroup X]
    [u : UniformSpace X] [IsUniformAddGroup X] [CompleteSpace X] :
    TranslationComplete X := by
  unfold TranslationComplete
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

theorem productComplete : C03_03Spec.ProductComplete := by
  intro 𝕜 _ ι E _ _ _ _ _ _ h
  let : ∀ i, UniformSpace (E i) := fun i => IsTopologicalAddGroup.rightUniformSpace (E i)
  have : ∀ i, IsUniformAddGroup (E i) := fun _ => isUniformAddGroup_of_addCommGroup
  have : ∀ i, CompleteSpace (E i) := h
  exact translationCompleteOfUniform (∀ i, E i)

theorem productFrechet : C03_03Spec.ProductFrechet := by
  intro 𝕜 _ ι _ E _ _ _ _ _ h
  have : ∀ i, IsTopologicalAddGroup (E i) := fun i => (h i).1.choose
  have : ∀ i, ContinuousSMul 𝕜 (E i) := fun i => (h i).1.choose_spec.1
  have : ∀ i, MetrizableSpace (E i) := fun i => (h i).1.choose_spec.2.1
  have : ∀ i, LocallyConvexSpace ℝ (E i) := fun i => (h i).2
  have hm : MetrizableSpace (∀ i, E i) := by
    let := fun i => pseudoMetrizableSpaceUniformity (E i)
    have := fun i => pseudoMetrizableSpaceUniformity_countably_generated (E i)
    infer_instance
  exact ⟨⟨inferInstance, inferInstance, hm,
    productComplete 𝕜 ι E (fun i => (h i).1.choose_spec.2.2)⟩, inferInstance⟩

private theorem closedFrechet (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [TopologicalSpace X]
    (h : FrechetSpace 𝕜 X) (S : Submodule 𝕜 X) (hs : IsClosed (S : Set X)) :
    FrechetSpace 𝕜 S := by
  obtain ⟨⟨ha, hc, hm, ht⟩, hl⟩ := h
  let := IsTopologicalAddGroup.rightUniformSpace X
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace X := ht
  have : CompleteSpace S := hs.isComplete.completeSpace_coe
  have : IsUniformAddGroup S := .comap S.subtype
  exact ⟨⟨inferInstance, inferInstance, MetrizableSpace.subtype (S : Set X), translationCompleteOfUniform S⟩,
    LocallyConvexSpace.induced (S.subtype.restrictScalars ℝ)⟩

theorem compatibility : C03_03Spec.Compatibility := by
  intro 𝕜 _ ι _ E _ _ _ _ _ h J F _ _ _ _ f g
  let S : Submodule 𝕜 (∀ i, E i) :=
    ⨅ j, LinearMap.ker ((f j).toLinearMap - (g j).toLinearMap)
  have mem (x) : x ∈ S ↔ ∀ j, f j x = g j x := by
    simp [S, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]
  have hs : IsClosed (S : Set (∀ i, E i)) := by
    have eq : (S : Set (∀ i, E i)) = ⋂ j, {x | f j x = g j x} := by
      ext x
      rw [Set.mem_iInter]
      exact mem x
    rw [eq]
    exact isClosed_iInter fun j => isClosed_eq (f j).continuous (g j).continuous
  exact ⟨S, mem, hs, closedFrechet 𝕜 _ (productFrechet 𝕜 ι E h) S hs⟩

end JointAnalysis.AN07.C03_03
