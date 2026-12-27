import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.CompletionQuotient
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.LCSCompletion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_04

open UniformSpace UniformSpace.Completion Topology Set
namespace JointAnalysis.AN07.CompletionQuotient
open CompletionQuotientSpec

private theorem completeTarget {𝕜 A B : Type*} [RCLike 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [UniformSpace A] [IsUniformAddGroup A]
    [UniformContinuousConstSMul 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] [UniformSpace B] [IsUniformAddGroup B]
    [UniformContinuousConstSMul 𝕜 B] [T2Space B] [CompleteSpace B]
    (f : A →L[𝕜] B) (hf : IsEmbedding f) (hd : DenseRange f) :
    ∃ e : Completion A ≃L[𝕜] B, ∀ x : A, e x = f x := by
  have hi : IsUniformInducing f := AddMonoidHom.isUniformInducing_of_isInducing hf.isInducing
  have he : IsUniformEmbedding f.fromCompletion :=
    (isUniformInducing_extension hi).isUniformEmbedding
  have hs : Function.Surjective f.fromCompletion := by
    intro b
    apply closure_minimal _ he.isClosedEmbedding.isClosed_range (hd b)
    exact range_subset_iff.mpr fun a => ⟨a, f.fromCompletion_apply_coe a⟩
  let e := LinearEquiv.ofBijective f.fromCompletion.toLinearMap ⟨he.injective, hs⟩
  have hc : Continuous e.symm := by
    apply he.isEmbedding.continuous_iff.mpr
    change Continuous (e ∘ e.symm)
    rw [show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply]
    exact continuous_id
  exact ⟨⟨e, f.fromCompletion.continuous, hc⟩, f.fromCompletion_apply_coe⟩

theorem agreement {𝕜 A B : Type*} [RCLike 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousSMul 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [ContinuousSMul 𝕜 B] [T2Space B] (f : A →L[𝕜] B)
    (hf : IsEmbedding f) (hd : DenseRange f) : Agreement f := by
  let := IsTopologicalAddGroup.rightUniformSpace A
  let := IsTopologicalAddGroup.rightUniformSpace B
  let : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  let : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  let := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 A
  let := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 B
  refine ⟨?_, fun _ => completeTarget f hf hd⟩
  let j : B →L[𝕜] Completion B := toComplL
  have hj : IsEmbedding j := (isUniformEmbedding_coe B).isEmbedding
  have dj : DenseRange j := denseRange_coe
  exact completeTarget (j.comp f) (hj.comp hf) (dj.comp hd j.continuous)

theorem quotientEmbedding {𝕜 T U : Type*} [RCLike 𝕜]
    [AddCommGroup T] [Module 𝕜 T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    [AddCommGroup U] [Module 𝕜 U] [TopologicalSpace U] [IsTopologicalAddGroup U]
    [ContinuousSMul 𝕜 U] (i : T →L[𝕜] U) (hi : IsEmbedding i) (di : DenseRange i)
    (K : Submodule 𝕜 T) (hK : IsClosed (K : Set T)) :
    let L := (K.map i.toLinearMap).topologicalClosure
    ∃ f : (T ⧸ K) →L[𝕜] (U ⧸ L),
      (∀ x, f (K.mkQ x) = L.mkQ (i x)) ∧ IsEmbedding f ∧ DenseRange f := by
  let L := (K.map i.toLinearMap).topologicalClosure
  have hker : K ≤ (L.mkQL.comp i).ker := by
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero L).mpr
    exact subset_closure (show i x ∈ K.map i.toLinearMap from ⟨x,hx,rfl⟩)
  let f := K.liftQL (L.mkQL.comp i) hker
  have hf (x : T) : f (K.mkQ x) = L.mkQ (i x) := rfl
  have ht : T2Space (T ⧸ K) := (C02_04.hausdorff K).mpr hK
  refine ⟨f, hf, IsInducing.isEmbedding ?_, ?_⟩
  · refine ⟨le_antisymm (continuous_iff_le_induced.mp f.continuous) ?_⟩
    intro S hS
    obtain ⟨V,hV,hpre⟩ := hi.isInducing.isOpen_iff.mp (hS.preimage K.continuous_mkQ)
    refine isOpen_induced_iff.mpr ⟨L.mkQ '' V, L.isOpenMap_mkQ V hV, ?_⟩
    ext q
    obtain ⟨x,rfl⟩ := K.mkQ_surjective q
    change f (K.mkQ x) ∈ L.mkQ '' V ↔ K.mkQ x ∈ S
    rw [hf]
    constructor
    · rintro ⟨y,hy,he⟩
      have hc : y - i x ∈ closure (i '' (K : Set T)) := (Submodule.Quotient.eq L).mp he
      -- Approximate the displacement by a member of K while staying inside V.
      obtain ⟨_,hv,k,hk,rfl⟩ := mem_closure_iff.mp hc
        ((fun z => z + i x) ⁻¹' V) (hV.preimage (continuous_id.add continuous_const))
        (by simpa using hy)
      have hx : k + x ∈ i ⁻¹' V := by
        change i (k + x) ∈ V
        rw [map_add]
        exact hv
      rw [hpre, mem_preimage, map_add, show K.mkQ k = 0 from
        (Submodule.Quotient.mk_eq_zero K).mpr hk, zero_add] at hx
      exact hx
    · intro hx
      exact ⟨i x, show x ∈ i ⁻¹' V by rw [hpre]; exact hx, rfl⟩
  · have d := L.mkQ_surjective.denseRange.comp di L.continuous_mkQ
    intro z
    have hsub : range (L.mkQ ∘ i) ⊆ range f :=
      range_subset_iff.mpr fun x => ⟨K.mkQ x, hf x⟩
    exact closure_mono hsub (d z)

theorem comparison : Comparison := by
  intro 𝕜 T _ _ _ _ _ _ _ K hK
  let := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 T
  obtain ⟨_,_,_,hs,hi,di⟩ := LCSCompletion.construction 𝕜 T
  refine ⟨hs, ?_⟩
  let i : T →L[𝕜] Completion T := toComplL
  let L := (K.map i.toLinearMap).topologicalClosure
  have ht : T2Space (Completion T ⧸ L) :=
    (C02_04.hausdorff L).mpr (K.map i.toLinearMap).isClosed_topologicalClosure
  obtain ⟨f,hf,he,hd⟩ := quotientEmbedding i hi di K hK
  exact ⟨f,hf,he,hd,agreement f he hd⟩

end JointAnalysis.AN07.CompletionQuotient
