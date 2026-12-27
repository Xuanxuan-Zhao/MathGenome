import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.LCSCompletion

open UniformSpace UniformSpace.Completion Topology Set Filter
namespace JointAnalysis.AN07.LCSCompletion
open LCSCompletionSpec

theorem construction : Construction := by
  intro 𝕜 E _ _ _ _ _ _ _
  let := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 E
  refine ⟨inferInstance, inferInstance, inferInstance, ?_,
    (isUniformEmbedding_coe E).isEmbedding, denseRange_coe⟩
  let φ := (smulAddHom 𝕜 E).compr₂ (toCompl : E →+ Completion E)
  have hc : Continuous (fun p : 𝕜 × E => φ p.1 p.2) :=
    continuous_toCompl.comp continuous_smul
  have d : IsDenseInducing (AddMonoidHom.id 𝕜) := ⟨IsInducing.id, denseRange_id⟩
  have e : IsDenseInducing (toCompl : E →+ Completion E) := isDenseInducing_coe
  let g := (d.prodMap e).extend (fun p : 𝕜 × E => φ p.1 p.2)
  have hg : Continuous g := d.extend_Z_bilin e hc
  have he : g = fun p : 𝕜 × Completion E => p.1 • p.2 := by
    funext ⟨a,x⟩
    change g (a,x) = a • x
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_eq (hg.comp (continuous_const.prodMk continuous_id))
        (continuous_const_smul a)
    | ih x => exact ((d.prodMap e).extend_eq hc (a,x)).trans (Completion.coe_smul a x)
  exact ⟨he ▸ hg⟩

theorem convexity : Convexity := by
  intro 𝕜 E _ _ _ _ _ _ _ _ _ _
  let := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 E
  have : ContinuousConstSMul ℝ E := ⟨fun r => by
    simpa only [IsScalarTower.algebraMap_smul] using
      (continuous_const_smul (T := E) (algebraMap ℝ 𝕜 r))⟩
  let ur := uniformContinuousConstSMul_of_continuousConstSMul ℝ E
  refine ⟨ur, inferInstance, ?_⟩
  apply (locallyConvexSpace_iff_exists_convex_subset_zero ℝ _).2
  intro U hU
  obtain ⟨V,hV,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset hU
  let i : E →L[ℝ] Completion E := toComplL
  have hi : i ⁻¹' V ∈ 𝓝 (0 : E) :=
    i.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨S,hS,hconv,hSV⟩ :=
    (locallyConvexSpace_iff_exists_convex_subset_zero ℝ E).1 inferInstance _ hi
  refine ⟨closure (i '' S), ?_, (hconv.linear_image i.toLinearMap).closure,
    (closure_minimal (image_subset_iff.mpr hSV) hcl).trans hsub⟩
  have hd : IsDenseInducing i := isDenseInducing_coe
  simpa only [map_zero] using hd.closure_image_mem_nhds hS

theorem extension : Extension := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ f
  let := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 E
  let := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
  exact ⟨f.fromCompletion, f.fromCompletion_apply_coe, fun g hg =>
    (f.fromCompletion_unique g fun x => (hg x).symm).symm⟩

theorem embedding : Embedding := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ _ _ f hf
  let := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 E
  let := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
  have hi : IsUniformInducing f := AddMonoidHom.isUniformInducing_of_isInducing hf.isInducing
  have he : IsUniformEmbedding f.completion :=
    (isUniformInducing_extension ((isUniformInducing_coe F).comp hi)).isUniformEmbedding
  refine ⟨f.completion_apply_coe, he.isEmbedding, le_antisymm ?_ ?_⟩
  · rintro _ ⟨z,rfl⟩
    induction z using Completion.induction_on with
    | hp => exact isClosed_closure.preimage f.completion.continuous
    | ih x => exact subset_closure ⟨x, (f.completion_apply_coe x).symm⟩
  · exact closure_minimal (range_subset_iff.mpr fun x => ⟨x, f.completion_apply_coe x⟩)
      he.isClosedEmbedding.isClosed_range

end JointAnalysis.AN07.LCSCompletion
