import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Manifolds
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.CompactBoundaryEmbedding
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Batteries.Tactic.OpenPrivate

open Function Set Filter Module Topology
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.CompactBoundaryEmbedding

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

private theorem bumpPair_hasSmoothExtensionAt [T2Space M] (hI : HasAmbientSmoothAtlas I M)
    {c : M} (b : SmoothBumpFunction I c) (x : M) :
    HasSmoothExtensionAt
      (fun z => (b ((extChartAt I x).symm z) • extChartAt I c ((extChartAt I x).symm z),
        b ((extChartAt I x).symm z)))
      (extChartAt I x).target (extChartAt I x x) := by
  let a := extChartAt I x
  let d := extChartAt I c
  let p := a x
  have hp : p ∈ a.target := mem_extChartAt_target x
  have hpx : a.symm p = x := a.left_inv (mem_extChartAt_source x)
  by_cases hx : x ∈ tsupport b
  · have hcx : x ∈ (chartAt H c).source := b.tsupport_subset_chartAt_source hx
    have domain_eq :
        I.symm ⁻¹' ((chartAt H x).symm ≫ₕ chartAt H c).source ∩ range I =
          a.target ∩ a.symm ⁻¹' (chartAt H c).source := by
      simp only [a, extChartAt_target, extChartAt_coe_symm,
        OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        preimage_inter, preimage_comp]
      ac_rfl
    have hp_overlap : p ∈ a.target ∩ a.symm ⁻¹' (chartAt H c).source :=
      ⟨hp, by simpa only [mem_preimage, hpx] using hcx⟩
    have ht := hI (chartAt H x) (chartAt H c) (chart_mem_atlas H x) (chart_mem_atlas H c) p
      (domain_eq ▸ hp_overlap)
    change HasSmoothExtensionAt (d ∘ a.symm)
      (I.symm ⁻¹' ((chartAt H x).symm ≫ₕ chartAt H c).source ∩ range I) p at ht
    rw [domain_eq] at ht
    obtain ⟨U, g, hU, hpU, hg, heq, _⟩ := ht
    let W := interior (a.symm ⁻¹' (chartAt H c).source)
    have hpW : p ∈ W := by
      apply mem_interior_iff_mem_nhds.mpr
      apply (continuousAt_extChartAt_symm x).preimage_mem_nhds
      simpa only [show (extChartAt I x).symm (extChartAt I x x) = x from hpx] using
        (chartAt H c).open_source.mem_nhds hcx
    let k : E → E × ℝ := fun z => (b.toContDiffBump (g z) • g z, b.toContDiffBump (g z))
    have hb : ContDiffOn ℝ ∞ (fun z => b.toContDiffBump (g z)) (U ∩ W) :=
      b.toContDiffBump.contDiff.comp_contDiffOn (hg.mono inter_subset_left)
    have hagree : ∀ z ∈ a.target ∩ (U ∩ W),
        k z = (b (a.symm z) • d (a.symm z), b (a.symm z)) := by
      intro z hz
      have hcs : a.symm z ∈ (chartAt H c).source :=
        interior_subset (s := a.symm ⁻¹' (chartAt H c).source) hz.2.2
      have hz_eq : g z = d (a.symm z) := heq ⟨⟨hz.1, hcs⟩, hz.2.1⟩
      simp only [k, hz_eq, b.eqOn_source hcs, comp_apply, d]
    exact ⟨U ∩ W, k, hU.inter isOpen_interior, ⟨hpU, hpW⟩,
      (hb.smul (hg.mono inter_subset_left)).prodMk hb, hagree, hagree p ⟨hp, hpU, hpW⟩⟩
  · let W := interior (a.symm ⁻¹' (tsupport b)ᶜ)
    have hpW : p ∈ W := by
      apply mem_interior_iff_mem_nhds.mpr
      apply (continuousAt_extChartAt_symm x).preimage_mem_nhds
      simpa only [show (extChartAt I x).symm (extChartAt I x x) = x from hpx] using
        (isClosed_tsupport b).isOpen_compl.mem_nhds hx
    have hagree : ∀ z ∈ W, (0 : E × ℝ) =
        (b (a.symm z) • d (a.symm z), b (a.symm z)) := by
      intro z hz
      have hz' : a.symm z ∉ tsupport b := interior_subset hz
      have hb : b (a.symm z) = 0 := notMem_support.mp fun hb => hz' (subset_tsupport _ hb)
      simpa only [hb, zero_smul] using (Prod.zero_eq_mk : (0 : E × ℝ) = (0, 0))
    exact ⟨W, fun _ => 0, isOpen_interior, hpW, contDiffOn_const,
      fun _ hz => hagree _ hz.2, hagree p hpW⟩

open private SmoothBumpCovering.embeddingPiTangent
  SmoothBumpCovering.embeddingPiTangent_injective
  SmoothBumpCovering.embeddingPiTangent_injective_mfderiv
  from Mathlib.Geometry.Manifold.WhitneyEmbedding

private theorem exists_embedding_of_ambient_atlas [T2Space M] [CompactSpace M]
    (hI : HasAmbientSmoothAtlas I M) :
    ∃ (d : ℕ) (i : M → EuclideanSpace ℝ (Fin d)),
      AmbientSmooth I (𝓡 d) i ∧ SmoothEmbedding I (𝓡 d) i := by
  classical
  let : IsManifold I ∞ M := hasAmbientSmoothAtlas_isManifold hI
  obtain ⟨ι, f, -⟩ :=
    SmoothBumpCovering.exists_isSubordinate I isClosed_univ (fun (x : M) _ => univ_mem)
  let : Fintype ι := f.fintype
  let V := ι → E × ℝ
  let : FiniteDimensional ℝ V := inferInstance
  let n := finrank ℝ V
  let L : V ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let i : M → EuclideanSpace ℝ (Fin n) := L ∘ f.embeddingPiTangent
  have hi : ContMDiff I (𝓡 n) ∞ i :=
    L.toDiffeomorph.contMDiff.comp f.embeddingPiTangent.contMDiff
  refine ⟨n, i, ⟨hi.continuous.continuousOn, ?_⟩, ⟨hi, ?_⟩, ?_⟩
  · intro x _
    let a := extChartAt I x
    let p := a x
    have hp : p ∈ a.target := mem_extChartAt_target x
    choose U g hU hpU hg heq hx using
      fun j : ι => bumpPair_hasSmoothExtensionAt hI (f j) x
    let W := ⋂ j, U j
    have hW : IsOpen W := isOpen_iInter_of_finite hU
    have hpW : p ∈ W := mem_iInter.mpr hpU
    let k : E → V := fun z j => g j z
    have hk : ContDiffOn ℝ ∞ k W := contDiffOn_pi.mpr fun j =>
      (hg j).mono (iInter_subset U j)
    have hagree : ∀ z ∈ a.target ∩ W, L (k z) = i (a.symm z) := by
      intro z hz
      apply congrArg L
      funext j
      exact heq j ⟨hz.1, mem_iInter.mp hz.2 j⟩
    refine ⟨W, L ∘ k, hW, hpW, L.contDiff.comp_contDiffOn hk, ?_, ?_⟩
    · intro z hz
      exact hagree z ⟨hz.1.1, hz.2⟩
    · exact hagree p ⟨hp, hpW⟩
  · intro x
    have hf := f.embeddingPiTangent.contMDiff.mdifferentiableAt (by simp) (x := x)
    change Injective (mfderiv I (𝓡 n) (L ∘ f.embeddingPiTangent) x)
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt hf, L.mfderiv_eq]
    exact L.injective.comp (SmoothBumpCovering.embeddingPiTangent_injective_mfderiv f x trivial)
  · exact (hi.continuous.isClosedEmbedding
      (L.injective.comp (SmoothBumpCovering.embeddingPiTangent_injective f))).isEmbedding

theorem exists_ambientSmoothEmbedding_euclidean_of_compact :
    exists_ambientSmoothEmbedding_euclidean_of_compactType := by
  intro E H M _ _ _ _ _ _ _ _ _ I hI
  exact exists_embedding_of_ambient_atlas hI

theorem exists_smoothEmbedding_euclidean_of_compact :
    exists_smoothEmbedding_euclidean_of_compactType := by
  intro E M _ _ _ _ _ _ _ _ _
  apply exists_embedding_of_ambient_atlas
  intro e d he hd x hx
  have ht := IsManifold.compatible_of_mem_maximalAtlas
    (I := 𝓘(ℝ, E)) (n := ∞)
    (IsManifold.subset_maximalAtlas he) (IsManifold.subset_maximalAtlas hd)
  refine ⟨(e.symm ≫ₕ d).source, e.symm ≫ₕ d, (e.symm ≫ₕ d).open_source, hx.1, ?_, ?_, rfl⟩
  · simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      id_comp, comp_id, preimage_id_eq, id_eq, range_id, inter_univ] using ht.1
  · intro y _
    rfl

end GeoEleven
