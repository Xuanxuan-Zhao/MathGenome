import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.GenomeAtlas
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Manifolds
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ProductData

namespace GeoEleven.GenomeAtlas

open Specs.GeoEleven.GenomeAtlas

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace N]
  {n m : ℕ}

theorem coordinates : coordinatesType := by
  intro E _ _ _
  exact ⟨ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm⟩

private def chartEquiv (a : E ≃L[ℝ] Euclidean n) :
    OpenPartialHomeomorph M E ≃ ModelChart n .euclidean M where
  toFun := chart a
  invFun c := c.transHomeomorph (modelHomeomorph a).symm
  left_inv c := by
    apply OpenPartialHomeomorph.ext
    · intro x
      exact (modelHomeomorph a).symm_apply_apply (c x)
    · intro z
      change c.symm ((modelHomeomorph a).symm (modelHomeomorph a z)) = c.symm z
      rw [Homeomorph.symm_apply_apply]
    · rfl
  right_inv c := by
    apply OpenPartialHomeomorph.ext
    · intro x
      exact (modelHomeomorph a).apply_symm_apply (c x)
    · intro z
      change c.symm (modelHomeomorph a ((modelHomeomorph a).symm z)) = c.symm z
      rw [Homeomorph.apply_symm_apply]
    · rfl

private theorem contDiffAt_conjugate (a : E ≃L[ℝ] Euclidean n)
    (b : F ≃L[ℝ] Euclidean m) (f : E → F) (z : E) :
    ContDiffAt ℝ ∞ (fun w => b (f (a.symm w))) (a z) ↔ ContDiffAt ℝ ∞ f z := by
  constructor
  · intro h
    have h' := (b.symm.toContinuousLinearMap.contDiff.contDiffAt.comp _ h).comp z
      a.toContinuousLinearMap.contDiff.contDiffAt
    simpa [Function.comp_def] using h'
  · intro h
    have hb := b.toContinuousLinearMap.contDiff.contDiffAt.comp z h
    rw [← a.symm_apply_apply z] at hb
    have h' := hb.comp (a z) a.symm.toContinuousLinearMap.contDiff.contDiffAt
    simpa [Function.comp_def] using h'

private theorem contDiffOnModel_iff (f : ModelSpace n .euclidean → ModelSpace n .euclidean)
    (s : Set (ModelSpace n .euclidean)) (hs : IsOpen s) :
    ContDiffOnModel ⊤ f s ↔
      ContDiffOn ℝ ∞ (fun z => (f ((Homeomorph.Set.univ (Euclidean n)).symm z)).val)
        ((Homeomorph.Set.univ (Euclidean n)).symm ⁻¹' s) := by
  let h := Homeomorph.Set.univ (Euclidean n)
  let t := h.symm ⁻¹' s
  have ht : IsOpen t := hs.preimage h.symm.continuous
  change _ ↔ ContDiffOn ℝ ∞ (fun z => (f (h.symm z)).val) t
  constructor
  · intro hf z hz
    obtain ⟨U, hU, hzU, g, hg, he⟩ := hf (h.symm z) hz
    have hz' : z ∈ U := hzU
    have hg' := (hg z hz').contDiffAt (hU.mem_nhds hz')
    apply (hg'.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [ht.mem_nhds hz, hU.mem_nhds hz'] with y hy hyU
    exact (he (h.symm y) hy hyU).symm
  · intro hf x hx
    refine ⟨t, ht, ?_, _, hf, ?_⟩
    · change h.symm (h x) ∈ s
      simpa
    · intro y _ _
      change (f (h.symm (h y))).val = (f y).val
      exact congrArg (fun w : ModelSpace n .euclidean => (f w).val) (h.symm_apply_apply y)

private theorem transition_forward (a : E ≃L[ℝ] Euclidean n)
    (c d : OpenPartialHomeomorph M E) :
    ContDiffOnModel ⊤ ((chart a c).symm.trans (chart a d))
      ((chart a c).symm.trans (chart a d)).source ↔
    ContDiffOn ℝ ∞ (c.symm.trans d) (c.symm.trans d).source := by
  let e := (chart a c).symm.trans (chart a d)
  let h := Homeomorph.Set.univ (Euclidean n)
  rw [contDiffOnModel_iff _ _ e.open_source]
  have hdom : h.symm ⁻¹' e.source = a.symm ⁻¹' (c.symm.trans d).source := by
    ext z
    simp only [e, mem_preimage, OpenPartialHomeomorph.trans_source]
    rfl
  change ContDiffOn ℝ ∞ (fun z => a (d (c.symm (a.symm z)))) (h.symm ⁻¹' e.source) ↔ _
  have ho : IsOpen (c.symm.trans d).source := (c.symm.trans d).open_source
  rw [hdom, (ho.preimage a.symm.continuous).contDiffOn_iff,
    ho.contDiffOn_iff]
  constructor
  · intro hs z hz
    apply (contDiffAt_conjugate a a (c.symm.trans d) z).mp
    exact hs (a := a z) (by simpa)
  · intro hs z hz
    have h := (contDiffAt_conjugate a a (c.symm.trans d) (a.symm z)).mpr (hs (a := a.symm z) hz)
    simpa using h

private theorem compatible_iff (a : E ≃L[ℝ] Euclidean n)
    (c d : OpenPartialHomeomorph M E) :
    ContDiffCompatible ⊤ (chart a c) (chart a d) ↔
      c.symm.trans d ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := by
  rw [ContDiffCompatible, contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  refine and_congr (transition_forward a c d) (transition_forward a d c) |>.trans ?_
  simp [contDiffPregroupoid, mfld_simps]

private theorem maximalExtension_image [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (a : E ≃L[ℝ] Euclidean n) (B : Set (OpenPartialHomeomorph M E))
    (hbase : atlas E M ⊆ B) (hmax : B ⊆ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) :
    maximalExtension ⊤ (chart a '' B) = chart a '' IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := by
  ext e
  obtain ⟨c, rfl⟩ := (chartEquiv a).surjective e
  constructor
  · intro he
    refine ⟨c, ?_, rfl⟩
    intro d hd
    have hcd := he (chart a d) (mem_image_of_mem _ (hbase hd))
    exact ⟨(compatible_iff a c d).1 hcd,
      (compatible_iff a d c).1 (SmoothManifolds.contDiffCompatible_symm hcd)⟩
  · rintro ⟨d, hd, he⟩
    have he' : d = c := (chartEquiv a).injective he
    subst d
    rintro _ ⟨d, hd, rfl⟩
    exact (compatible_iff a c d).2 (IsManifold.compatible_of_mem_maximalAtlas ‹_› (hmax hd))

theorem toGenome : toGenomeType := by
  intro E M _ _ _ _ hT2 hSC _ _ n a
  let A := chart a '' atlas E M
  have hA : IsContDiffAtlas ⊤ A := by
    constructor
    · intro x
      exact ⟨chart a (chartAt E x), mem_image_of_mem _ (chart_mem_atlas E x), mem_chart_source E x⟩
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
      exact (compatible_iff a c d).2 (StructureGroupoid.compatible _ hc hd)
  refine ⟨⟨⟨hT2, hSC, A, hA.1⟩, ⟨_, SmoothManifolds.maximalExtension_isMaximal hA⟩⟩, ?_⟩
  exact maximalExtension_image a _ Subset.rfl IsManifold.subset_maximalAtlas

theorem fromGenome : fromGenomeType := by
  classical
  intro E M _ _ _ _ n a S
  let A := S.smoothStructure.val
  let e := chartEquiv (M := M) a
  have hA := S.smoothStructure.property
  choose d hd hx using hA.1.1
  let c : ChartedSpace E M :=
    { atlas := e ⁻¹' A
      chartAt := fun x => e.symm (d x)
      mem_chart_source := fun x => hx x
      chart_mem_atlas := fun x => show e (e.symm (d x)) ∈ A from
        (e.apply_symm_apply (d x)).symm ▸ hd x }
  let := c
  have hM : IsManifold 𝓘(ℝ, E) ∞ M :=
    { compatible := fun hc hd => (compatible_iff a _ _).1 (hA.1.2 _ hc _ hd) }
  refine ⟨c, hM, ?_⟩
  have hB : chart a '' atlas E M = A := by
    change e '' (e ⁻¹' A) = A
    exact e.surjective.image_preimage _
  have hm : maximalExtension ⊤ A = A :=
    hA.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas hA.1)
      (SmoothManifolds.subset_maximalExtension hA.1)
  unfold Matches
  rw [← maximalExtension_image a _ Subset.rfl IsManifold.subset_maximalAtlas, hB, hm]

theorem mathlibRoundTrip : mathlibRoundTripType := by
  intro E M _ _ t c d hc hd n a S h₁ h₂
  have he := h₁.symm.trans h₂
  have h := (chartEquiv (M := M) a).injective.image_injective he
  exact ⟨h, (sameSmoothStructure_iff_maximalAtlas_eq M c d 𝓘(ℝ, E)).mpr h⟩

theorem genomeRoundTrip : genomeRoundTripType := by
  intro E M _ _ _ _ _ n a S T hS hT
  have hEq := hS.trans hT.symm
  have hid := SmoothManifolds.manifoldContDiff_id ⊤ _ S.smoothStructure.property.1
  refine ⟨hEq, ⟨⟨Equiv.refl M, ?_, ?_⟩, fun _ => rfl⟩⟩
  · rw [← hEq]
    exact hid
  · rw [← hEq]
    exact hid

private theorem chartTest_of_smoothOn [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    {c : OpenPartialHomeomorph M E} {d : OpenPartialHomeomorph N F}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ N)
    {f : M → N} {s : Set M} (hs : IsOpen s) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f s)
    {x : M} (hx : x ∈ s) (hxc : x ∈ c.source) (hxd : f x ∈ d.source) :
    ChartContDiffAt ⊤ (chart a c) (chart b d) f x := by
  have hfx := (hf x hx).continuousWithinAt.continuousAt (hs.mem_nhds hx)
  obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.mp
    (inter_mem (hs.mem_nhds hx) (hfx.preimage_mem_nhds (d.open_source.mem_nhds hxd)))
  let U := a.symm ⁻¹' (c.target ∩ c.symm ⁻¹' V)
  have hU : IsOpen U := (c.isOpen_inter_preimage_symm hV).preimage a.symm.continuous
  have hxU : a (c x) ∈ U := by
    change a.symm (a (c x)) ∈ c.target ∩ c.symm ⁻¹' V
    rw [a.symm_apply_apply]
    exact ⟨c.map_source hxc, show c.symm (c x) ∈ V by rwa [c.left_inv hxc]⟩
  let g := d ∘ f ∘ c.symm
  refine ⟨U, hU, hxU, fun z => b (g (a.symm z)), hU.contDiffOn_iff.mpr ?_, ?_⟩
  · intro z hz
    have hz' : a.symm z ∈ c.target ∩ c.symm ⁻¹' V := hz
    let y := c.symm (a.symm z)
    have hcy : c y = a.symm z := c.right_inv hz'.1
    have hyc : y ∈ c.source := c.map_target hz'.1
    have hys : y ∈ s := (hVsub hz'.2).1
    have hyd : f y ∈ d.source := (hVsub hz'.2).2
    have hy := (hf y hys).contMDiffAt (hs.mem_nhds hys)
    have hg := ((contMDiffAt_iff_of_mem_maximalAtlas hc hd hyc hyd).mp hy).2
    have hg' : ContDiffAt ℝ ∞ g (c y) :=
      hg.contDiffAt (by simp [mfld_simps])
    rw [hcy] at hg'
    simpa using (contDiffAt_conjugate a b g (a.symm z)).2 hg'
  · filter_upwards [c.open_source.mem_nhds hxc] with y hy
    change b (d (f (c.symm (a.symm (a (c y)))))) = b (d (f y))
    rw [a.symm_apply_apply, c.left_inv hy]

private theorem smoothOn_of_chartTest [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    {c : OpenPartialHomeomorph M E} {d : OpenPartialHomeomorph N F}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ N)
    {f : M → N} {x : M} (hxc : x ∈ c.source) (hxd : f x ∈ d.source)
    (hf : ContinuousAt f x) (h : ChartContDiffAt ⊤ (chart a c) (chart b d) f x) :
    ∃ s : Set M, IsOpen s ∧ x ∈ s ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f s := by
  obtain ⟨U, hU, hxU, G, hG, he⟩ := h
  change a (c x) ∈ U at hxU
  change (fun y => G (a (c y))) =ᶠ[𝓝 x] fun y => b (d (f y)) at he
  have hA : ContinuousAt (fun y => a (c y)) x := a.continuous.continuousAt.comp (c.continuousAt hxc)
  obtain ⟨s, hsSub, hs, hxs⟩ := mem_nhds_iff.mp (inter_mem (inter_mem
    (inter_mem (c.open_source.mem_nhds hxc) (hf.preimage_mem_nhds (d.open_source.mem_nhds hxd)))
    (hA.preimage_mem_nhds (hU.mem_nhds hxU))) he)
  refine ⟨s, hs, hxs, fun y hy => ?_⟩
  obtain ⟨⟨⟨hyc, hyd⟩, hyU⟩, hyEq⟩ := hsSub hy
  change G (a (c y)) = b (d (f y)) at hyEq
  have hrecon : ∀ v ∈ s, d.symm (b.symm (G (a (c v)))) = f v := by
    intro v hv
    obtain ⟨⟨⟨_, hvd⟩, _⟩, hve⟩ := hsSub hv
    change G (a (c v)) = b (d (f v)) at hve
    rw [hve, b.symm_apply_apply, d.left_inv hvd]
  have hGy : ContDiffAt ℝ ∞ G (a (c y)) := hG.contDiffAt (hU.mem_nhds hyU)
  have hAc : ContinuousAt (fun v => a (c v)) y :=
    a.continuous.continuousAt.comp (c.continuousAt hyc)
  have hGA : ContinuousAt (fun v => G (a (c v))) y := hGy.continuousAt.comp' (f := fun v : M => a (c v)) (x := y) hAc
  have hCG : ContinuousAt (fun v => b.symm (G (a (c v)))) y :=
    b.symm.continuous.continuousAt.comp hGA
  have hdy : b.symm (G (a (c y))) ∈ d.target := by
    rw [hyEq, b.symm_apply_apply]
    exact d.map_source hyd
  have hfy : ContinuousAt f y := by
    have hh : ContinuousAt (fun v => d.symm (b.symm (G (a (c v))))) y :=
      (d.symm.continuousAt hdy).comp' (f := fun v : M => b.symm (G (a (c v)))) (x := y) hCG
    apply hh.congr
    filter_upwards [hs.mem_nhds hy] with v hv using hrecon v hv
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_iff_of_mem_maximalAtlas hc hd hyc hyd).mpr
  refine ⟨hfy, ?_⟩
  have hg : ContDiffAt ℝ ∞ (fun z => b.symm (G (a z))) (c y) :=
    (b.symm.toContinuousLinearMap.contDiff.contDiffAt.comp _ hGy).comp _
      a.toContinuousLinearMap.contDiff.contDiffAt
  have hcs : ContinuousAt c.symm (c y) := c.symm.continuousAt (c.map_source hyc)
  have hpre : c.symm ⁻¹' s ∈ 𝓝 (c y) :=
    hcs.preimage_mem_nhds (by simpa only [c.left_inv hyc] using hs.mem_nhds hy)
  have hEq : (d ∘ f ∘ c.symm) =ᶠ[𝓝 (c y)] fun z => b.symm (G (a z)) := by
    filter_upwards [hpre, c.open_target.mem_nhds (c.map_source hyc)] with z hz hzt
    have hez := (hsSub hz).2
    change G (a (c (c.symm z))) = b (d (f (c.symm z))) at hez
    rw [c.right_inv hzt] at hez
    simp [Function.comp_def, hez]
  exact (hg.congr_of_eventuallyEq hEq).contDiffWithinAt

theorem smoothAt : smoothAtType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ n m a b S T hS hT f x
  unfold Matches at hS hT
  constructor
  · rintro ⟨s, hs, hx, hf⟩
    refine ⟨(hf x hx).continuousWithinAt.continuousAt (hs.mem_nhds hx), ?_⟩
    rw [hS, hT]
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hxc hxd
    exact chartTest_of_smoothOn a b hc hd hs hf hx hxc hxd
  · intro h
    let c := chartAt E x
    let d := chartAt F (f x)
    have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
      IsManifold.subset_maximalAtlas (chart_mem_atlas E x)
    have hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ N :=
      IsManifold.subset_maximalAtlas (chart_mem_atlas F (f x))
    have hxc := mem_chart_source E x
    have hxd := mem_chart_source F (f x)
    exact smoothOn_of_chartTest a b hc hd hxc hxd h.1
      (h.2 _ (hS ▸ mem_image_of_mem _ hc) _ (hT ▸ mem_image_of_mem _ hd) hxc hxd)

theorem smoothMaps : smoothMapsType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ n m a b S T hS hT f
  have hl : ∀ (s : Set M), IsOpen s →
      (ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f s ↔
        ManifoldSmoothOn S.smoothStructure.val T.smoothStructure.val f s) := by
    intro s hs
    constructor
    · intro hf x hx
      exact (smoothAt hS hT f x).1 ⟨s, hs, hx, hf⟩
    · intro hf x hx
      obtain ⟨u, hu, hxu, hfu⟩ := (smoothAt hS hT f x).2 (hf x hx)
      exact ((hfu x hxu).contMDiffAt (hu.mem_nhds hxu)).contMDiffWithinAt
  exact ⟨by simpa only [contMDiffOn_univ, IsSmoothMap, ManifoldContDiffOn,
    mem_univ, true_implies, ManifoldContDiff] using hl univ isOpen_univ, hl⟩

private theorem chart_prod (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (C : ProductCoordinates n .euclidean m .euclidean .euclidean)
    (c : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N F) :
    chart ((a.prodCongr b).trans C.linearEquiv) (c.prod d) =
      productChart C (chart a c) (chart b d) := by
  apply OpenPartialHomeomorph.ext
  · intro x
    apply Subtype.ext
    rfl
  · intro z
    rfl
  · simp [chart, SmoothManifolds.productChart_source]

theorem product : productType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ n m a b S T hS hT C
  let : ChartedSpace (E × F) (M × N) := prodChartedSpace E M F N
  have : IsManifold 𝓘(ℝ, E × F) ∞ (M × N) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod M N
  obtain ⟨P, hP, hmax⟩ := SmoothManifolds.exists_product_smoothManifold S T C
  refine ⟨P, hP, hP.symm ▸ hmax, ?_⟩
  let B := image2 OpenPartialHomeomorph.prod (IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ N)
  let k := (a.prodCongr b).trans C.linearEquiv
  have hB : productAtlas C S.smoothStructure.val T.smoothStructure.val = chart k '' B := by
    rw [show S.smoothStructure.val = _ from hS, show T.smoothStructure.val = _ from hT]
    ext q
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨c.prod d, ⟨c, hc, d, hd, rfl⟩, chart_prod a b C c d⟩
    · rintro ⟨_, ⟨c, hc, d, hd, rfl⟩, rfl⟩
      exact ⟨chart a c, mem_image_of_mem _ hc, chart b d, mem_image_of_mem _ hd,
        chart_prod a b C c d⟩
  have hbase : atlas (E × F) (M × N) ⊆ B := by
    rintro _ ⟨c, hc, d, hd, rfl⟩
    exact ⟨c, IsManifold.subset_maximalAtlas hc, d, IsManifold.subset_maximalAtlas hd, rfl⟩
  have hsub : B ⊆ IsManifold.maximalAtlas 𝓘(ℝ, E × F) ∞ (M × N) := by
    rintro _ ⟨c, hc, d, hd, rfl⟩
    rw [modelWithCornersSelf_prod]
    exact IsManifold.mem_maximalAtlas_prod hc hd
  unfold Matches
  refine hmax.trans ?_
  change maximalExtension ⊤ (productAtlas C S.smoothStructure.val T.smoothStructure.val) = _
  rw [hB]
  exact maximalExtension_image k B hbase hsub

private theorem chart_subtypeRestr (a : E ≃L[ℝ] Euclidean n)
    (c : OpenPartialHomeomorph M E) (s : TopologicalSpace.Opens M) (hs : Nonempty s) :
    chart a (c.subtypeRestr hs) = (chart a c).subtypeRestr hs := by
  simp only [chart, OpenPartialHomeomorph.subtypeRestr_def,
    OpenPartialHomeomorph.trans_transHomeomorph]

theorem restriction : restrictionType := by
  intro E M _ _ _ _ _ n a S hS s
  obtain ⟨R, hR, hmax, _⟩ := SmoothManifolds.exists_openSubset_smoothManifold S s.carrier s.isOpen
  refine ⟨R, hR, hR.symm ▸ hmax, ?_⟩
  let B : Set (OpenPartialHomeomorph s E) := { e | ∃ hs : Nonempty s,
    ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, e = c.subtypeRestr hs }
  have hB : openSubsetAtlas S.smoothStructure.val s.carrier s.isOpen = chart a '' B := by
    unfold Matches at hS
    rw [hS]
    ext q
    constructor
    · rintro ⟨hs, _, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨c.subtypeRestr hs, ⟨hs, c, hc, rfl⟩, chart_subtypeRestr a c s hs⟩
    · rintro ⟨_, ⟨hs, c, hc, rfl⟩, rfl⟩
      exact ⟨hs, chart a c, mem_image_of_mem _ hc, chart_subtypeRestr a c s hs⟩
  have hbase : atlas E s ⊆ B := by
    intro e he
    obtain ⟨x, hx⟩ := mem_iUnion.mp he
    exact ⟨⟨x⟩, chartAt E (x : M), IsManifold.subset_maximalAtlas (chart_mem_atlas E _), hx⟩
  have hsub : B ⊆ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ s := by
    rintro _ ⟨hs, c, hc, rfl⟩ e he
    obtain ⟨x, rfl⟩ := TopologicalSpace.Opens.chart_eq hs he
    let d := chartAt E (x : M)
    have hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
      IsManifold.subset_maximalAtlas (chart_mem_atlas E _)
    constructor
    · exact (contDiffGroupoid ∞ 𝓘(ℝ, E)).mem_of_eqOnSource
        (closedUnderRestriction' (IsManifold.compatible_of_mem_maximalAtlas hc hd)
          (c.isOpen_inter_preimage_symm s.isOpen)) (c.subtypeRestr_symm_trans_subtypeRestr hs d)
    · exact (contDiffGroupoid ∞ 𝓘(ℝ, E)).mem_of_eqOnSource
        (closedUnderRestriction' (IsManifold.compatible_of_mem_maximalAtlas hd hc)
          (d.isOpen_inter_preimage_symm s.isOpen)) (d.subtypeRestr_symm_trans_subtypeRestr hs c)
  unfold Matches
  refine hmax.trans ?_
  change maximalExtension ⊤ (openSubsetAtlas S.smoothStructure.val s.carrier s.isOpen) = _
  rw [hB]
  exact maximalExtension_image a B hbase hsub

end GeoEleven.GenomeAtlas
