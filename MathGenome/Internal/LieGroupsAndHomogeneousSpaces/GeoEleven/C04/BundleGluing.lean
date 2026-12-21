import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.BundleGluing
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

open Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace GeoEleven.BundleGluing

open Specs.GeoEleven.BundleGluing

variable {B F ι : Type*} [TopologicalSpace B] [TopologicalSpace F] {U : ι → Opens B}
  (D : Cocycle U F)

omit [TopologicalSpace F] in
@[simp]
theorem projection_include (i : ι) (x : U i × F) :
    projection D (includeProduct D i x) = x.1.val := rfl

omit [TopologicalSpace F] in
theorem include_change (i j : ι) (b : ((U i : Set B) ∩ U j : Set B)) (f : F) :
    includeProduct D j (⟨b, b.property.2⟩, f) =
      includeProduct D i (⟨b, b.property.1⟩, D.change i j b f) :=
  Quotient.sound ⟨b.property.1, rfl, rfl⟩

theorem continuous_projection : Continuous (projection D) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_sigma fun _ => continuous_subtype_val.comp continuous_fst)

omit [TopologicalSpace F] in
private theorem include_injective (i : ι) : Function.Injective (includeProduct D i) := by
  rintro ⟨b, f⟩ ⟨c, g⟩ he
  obtain ⟨_, hb, hf⟩ := Quotient.exact he
  have hbc : b = c := Subtype.ext hb
  subst c
  change D.change i i ⟨b, b.property, b.property⟩ f = g at hf
  rw [D.identity] at hf
  subst g
  rfl

omit [TopologicalSpace F] in
private theorem include_range (i : ι) :
    range (includeProduct D i) = projection D ⁻¹' (U i : Set B) := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact x.1.property
  · refine Quotient.inductionOn q ?_
    rintro ⟨j, b, f⟩ (hi : b.val ∈ U i)
    exact ⟨_, (include_change D i j ⟨b, hi, b.property⟩ f).symm⟩

private def ambient (i : ι) (x : U i × F) : B × F := (x.1.val, x.2)

private theorem ambient_openEmbedding (i : ι) :
    IsOpenEmbedding (ambient i : U i × F → B × F) :=
  (U i).isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id

omit [TopologicalSpace F] in
theorem transition_apply (i j : ι) (p : B × F) (hp : p.1 ∈ (U i : Set B) ∩ U j) :
    transition D i j p = (p.1, D.change i j ⟨p.1, hp⟩ p.2) := by
  simp [transition, hp]

variable (hcont : ∀ i j, ContinuousOn (transition D i j)
  (Prod.fst ⁻¹' ((U i : Set B) ∩ U j)))

include hcont in
theorem include_openEmbedding (i : ι) : IsOpenEmbedding (includeProduct D i) := by
  refine .of_continuous_injective_isOpenMap
    (isQuotientMap_quotient_mk'.continuous.comp continuous_sigmaMk) (include_injective D i) ?_
  intro s hs
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  apply isOpen_sigma_iff.mpr
  intro j
  have hs' := (ambient_openEmbedding (F := F) i).isOpenMap s hs
  have hW := ((U i).isOpen.inter (U j).isOpen).preimage (continuous_fst (Y := F))
  have hopen := (hcont i j).isOpen_inter_preimage hW hs'
  convert hopen.preimage (ambient_openEmbedding (F := F) j).continuous using 1
  ext x
  change includeProduct D j x ∈ includeProduct D i '' s ↔
    (ambient j x).1 ∈ (U i : Set B) ∩ U j ∧ transition D i j (ambient j x) ∈ ambient i '' s
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨hi, hb, hf⟩ := Quotient.exact he.symm
    have hx : (ambient j x).1 ∈ (U i : Set B) ∩ U j := ⟨hi, x.1.property⟩
    refine ⟨hx, y, hy, ?_⟩
    rw [transition_apply D i j _ hx]
    exact Prod.ext hb.symm hf.symm
  · rintro ⟨hx, y, hy, he⟩
    rw [transition_apply D i j _ hx] at he
    have heq : includeProduct D j x = includeProduct D i y :=
      Quotient.sound ⟨hx.1, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
    exact ⟨y, hy, heq.symm⟩

private noncomputable def productHomeomorph (i : ι) :
    U i × F ≃ₜ (projection D ⁻¹' (U i : Set B)) :=
  (include_openEmbedding D hcont i).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (include_range D i))

theorem quotientProductCharts : quotientProductChartsType := by
  intro B F ι _ _ U D cover hcont
  have hOpen (i : ι) : IsOpen (projection D ⁻¹' (U i : Set B)) :=
    (U i).isOpen.preimage (continuous_projection D)
  let e := productHomeomorph D hcont
  refine ⟨continuous_projection D, fun i => ⟨hOpen i, e i, fun _ => rfl⟩,
    include_change D, ?_, ?_⟩
  · intro hB hF
    let := hB
    let := hF
    constructor
    intro x y hxy
    by_cases hb : projection D x = projection D y
    · obtain ⟨i, hi⟩ := cover (projection D x)
      let x' : (projection D ⁻¹' (U i : Set B)) := ⟨x, hi⟩
      let y' : (projection D ⁻¹' (U i : Set B)) := ⟨y, show projection D y ∈ U i from hb ▸ hi⟩
      have hn : (e i).symm x' ≠ (e i).symm y' := fun h =>
        hxy (congrArg Subtype.val ((e i).symm.injective h))
      obtain ⟨s, t, hs, ht, hx, hy, hd⟩ := t2_separation hn
      have emb := include_openEmbedding D hcont i
      exact ⟨_, _, emb.isOpenMap s hs, emb.isOpenMap t ht,
        ⟨_, hx, congrArg Subtype.val ((e i).apply_symm_apply x')⟩,
        ⟨_, hy, congrArg Subtype.val ((e i).apply_symm_apply y')⟩,
        hd.image emb.injective.injOn (subset_univ s) (subset_univ t)⟩
    · obtain ⟨s, t, hs, ht, hx, hy, hd⟩ := t2_separation hb
      exact ⟨_, _, hs.preimage (continuous_projection D), ht.preimage (continuous_projection D),
        hx, hy, hd.preimage _⟩
  · intro hB hF
    let := hB
    let := hF
    obtain ⟨J, hJ, hUnion⟩ := isOpen_iUnion_countable (fun i => (U i : Set B))
      (fun i => (U i).isOpen)
    let : Countable J := hJ.to_subtype
    let (i : J) : SecondCountableTopology (projection D ⁻¹' (U i.val : Set B)) :=
      (e i).symm.isEmbedding.secondCountableTopology
    apply secondCountableTopology_of_countable_cover
      (U := fun i : J => projection D ⁻¹' (U i.val : Set B)) (fun i => hOpen i)
    apply eq_univ_of_forall
    intro q
    have hq : projection D q ∈ ⋃ i, (U i : Set B) := mem_iUnion.mpr (cover _)
    rw [← hUnion] at hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    obtain ⟨hij, hqi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hij⟩, hqi⟩


private noncomputable def openPartialHomeomorphOfSubsets
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (hs : IsOpen s) (ht : IsOpen t) (e : s ≃ₜ t)
    (forward : X → Y) (backward : Y → X) : OpenPartialHomeomorph X Y := by
  classical
  let f := fun x => if h : x ∈ s then (e ⟨x, h⟩).val else forward x
  let g := fun y => if h : y ∈ t then (e.symm ⟨y, h⟩).val else backward y
  have hf {x} (hx : x ∈ s) : f x = (e ⟨x, hx⟩).val := dite_eq_left hx
  have hg {y} (hy : y ∈ t) : g y = (e.symm ⟨y, hy⟩).val := dite_eq_left hy
  refine
    { toFun := f
      invFun := g
      source := s
      target := t
      map_source' := fun x hx => by rw [hf hx]; exact (e ⟨x, hx⟩).property
      map_target' := fun y hy => by rw [hg hy]; exact (e.symm ⟨y, hy⟩).property
      left_inv' := ?_
      right_inv' := ?_
      open_source := hs
      open_target := ht
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro x hx
    rw [hf hx, hg (e ⟨x, hx⟩).property]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  · intro y hy
    rw [hg hy, hf (e.symm ⟨y, hy⟩).property]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr fun x => (hf x.property).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr fun y => (hg y.property).symm

omit [TopologicalSpace F] in
private theorem ambient_range (i : ι) :
    range (ambient i : U i × F → B × F) = (U i : Set B) ×ˢ univ := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1.property, mem_univ _⟩
  · exact fun hp => ⟨(⟨p.1, hp.1⟩, p.2), rfl⟩

private noncomputable def ambientHomeomorph (i : ι) :
    U i × F ≃ₜ ((U i : Set B) ×ˢ (univ : Set F)) :=
  (ambient_openEmbedding (F := F) i).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (ambient_range i))

variable (cover : ∀ b : B, ∃ i, b ∈ U i)

private noncomputable def productChart (i : ι) : OpenPartialHomeomorph (TotalSpace D) (B × F) :=
  openPartialHomeomorphOfSubsets
    ((U i).isOpen.preimage (continuous_projection D)) ((U i).isOpen.prod isOpen_univ)
    ((productHomeomorph D hcont i).symm.trans (ambientHomeomorph i))
    (fun q => ambient q.out.1 q.out.2)
    (fun p => includeProduct D (cover p.1).choose (⟨p.1, (cover p.1).choose_spec⟩, p.2))

private theorem productChart_include (i : ι) (x : U i × F) :
    productChart D hcont cover i (includeProduct D i x) = ambient i x := by
  classical
  change (if h : includeProduct D i x ∈ projection D ⁻¹' (U i : Set B) then
    ((productHomeomorph D hcont i).symm.trans (ambientHomeomorph i)
      ⟨includeProduct D i x, h⟩).val else _) = ambient i x
  rw [dite_eq_left (show includeProduct D i x ∈ projection D ⁻¹' (U i : Set B) from x.1.property)]
  change ((ambientHomeomorph i) ((productHomeomorph D hcont i).symm
    ((productHomeomorph D hcont i) x))).val = ambient i x
  rw [Homeomorph.symm_apply_apply]
  rfl

private theorem productChart_base (i : ι) {q : TotalSpace D}
    (hq : q ∈ (productChart D hcont cover i).source) :
    (productChart D hcont cover i q).1 = projection D q := by
  change q ∈ projection D ⁻¹' (U i : Set B) at hq
  rw [← include_range D i] at hq
  obtain ⟨x, rfl⟩ := hq
  rw [productChart_include]
  rfl

private theorem productChart_inverse (i : ι) (x : U i × F) :
    (productChart D hcont cover i).symm (ambient i x) = includeProduct D i x := by
  rw [← productChart_include D hcont cover i x,
    (productChart D hcont cover i).left_inv (show projection D (includeProduct D i x) ∈ U i
      from x.1.property)]

private theorem productChart_transition (i j : ι) {p : B × F}
    (hp : p.1 ∈ (U i : Set B) ∩ U j) :
    productChart D hcont cover i ((productChart D hcont cover j).symm p) = transition D i j p := by
  rcases p with ⟨b, f⟩
  rw [transition_apply D i j _ hp]
  change productChart D hcont cover i
    ((productChart D hcont cover j).symm (ambient j (⟨b, hp.2⟩, f))) = _
  rw [productChart_inverse, include_change D i j ⟨b, hp⟩, productChart_include]
  rfl


section Atlas

open ChartedSpace IsManifold

variable {M P H E : Type*} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace H P]
  {I : ModelWithCorners ℝ E H} (e : ι → OpenPartialHomeomorph M P)
  (covered : ∀ x : M, ∃ i, x ∈ (e i).source)

@[instance_reducible]
private noncomputable def gluedAtlas : ChartedSpace H M where
  atlas := {a | ∃ i c, c ∈ atlas H P ∧ a = (e i).trans c}
  chartAt x := (e (covered x).choose).trans (chartAt H (e (covered x).choose x))
  mem_chart_source x := ⟨(covered x).choose_spec, mem_chart_source _ _⟩
  chart_mem_atlas x := ⟨(covered x).choose, _, chart_mem_atlas _ _, rfl⟩

variable [IsManifold I ∞ P]
  (smoothOverlap : ∀ i j, ContMDiffOn I I ∞ ((e j).symm.trans (e i))
    ((e j).symm.trans (e i)).source)

include smoothOverlap in
private theorem gluedAtlas_isManifold :
    @IsManifold ℝ _ E _ _ H _ I ∞ M _ (gluedAtlas e covered) := by
  let C := gluedAtlas (H := H) e covered
  refine IsManifold.mk' I ∞ M (gr := ⟨?_⟩)
  rintro _ _ ⟨i, c, hc, rfl⟩ ⟨j, d, hd, rfl⟩
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_assoc, ← OpenPartialHomeomorph.trans_assoc (e i).symm]
  refine symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn
    (subset_maximalAtlas hc) (subset_maximalAtlas hd) ?_ ?_
  · exact smoothOverlap j i
  · exact smoothOverlap i j

variable (I) in
private theorem gluedAtlas_chart_smooth
    [C : ChartedSpace H M] [IsManifold I ∞ M]
    (hmem : ∀ i c, c ∈ atlas H P → (e i).trans c ∈ atlas H M)
    (i : ι) :
    ContMDiffOn I I ∞ (e i) (e i).source ∧
      ContMDiffOn I I ∞ (e i).symm (e i).target := by
  constructor
  · intro x hx
    let c := chartAt H (e i x)
    let a := (e i).trans c
    have ha : a ∈ maximalAtlas I ∞ M := subset_maximalAtlas (hmem i c (chart_mem_atlas _ _))
    have hax : x ∈ a.source := ⟨hx, mem_chart_source _ _⟩
    have hc : c ∈ maximalAtlas I ∞ P := chart_mem_maximalAtlas _
    have hs := (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hax.2)).comp x
      (contMDiffAt_of_mem_maximalAtlas ha hax)
    apply ContMDiffAt.contMDiffWithinAt
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [a.open_source.mem_nhds hax] with y hy
    exact (c.left_inv hy.2).symm
  · intro y hy
    let c := chartAt H y
    let a := (e i).trans c
    have hc : c ∈ maximalAtlas I ∞ P := chart_mem_maximalAtlas _
    have ha : a ∈ maximalAtlas I ∞ M := subset_maximalAtlas (hmem i c (chart_mem_atlas _ _))
    have hcy : y ∈ c.source := mem_chart_source _ _
    have hxy : (e i).symm y ∈ a.source := by
      refine ⟨(e i).map_target hy, ?_⟩
      change e i ((e i).symm y) ∈ c.source
      rwa [(e i).right_inv hy]
    have htarget : c y ∈ a.target := by
      have ht := a.map_source hxy
      change c (e i ((e i).symm y)) ∈ a.target at ht
      rwa [(e i).right_inv hy] at ht
    have hs := (contMDiffAt_symm_of_mem_maximalAtlas ha htarget).comp y
      (contMDiffAt_of_mem_maximalAtlas hc hcy)
    apply ContMDiffAt.contMDiffWithinAt
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hcy] with z hz
    change (e i).symm z = (e i).symm (c.symm (c z))
    rw [c.left_inv hz]

end Atlas


section Smooth

open ChartedSpace

theorem smoothGluing : smoothGluingType := by
  intro B F ι _ _ U EB EF _ _ _ _ _ _ _ _ _ _ _ _ _ _ D cover hsmooth
  let hcont := fun i j => (hsmooth i j).continuousOn
  obtain ⟨_, _, _, hT2, hSC⟩ := quotientProductCharts D cover hcont
  let e := productChart D hcont cover
  have covered (q : TotalSpace D) : ∃ i, q ∈ (e i).source := cover (projection D q)
  let J := 𝓘(ℝ, EB).prod 𝓘(ℝ, EF)
  have smoothOverlap (i j : ι) :
      ContMDiffOn J J ∞ ((e j).symm.trans (e i)) ((e j).symm.trans (e i)).source := by
    have hover p (hp : p ∈ ((e j).symm.trans (e i)).source) :
        p.1 ∈ (U i : Set B) ∩ U j := by
      have hj : p.1 ∈ U j := (show p ∈ (U j : Set B) ×ˢ (univ : Set F) from hp.1).1
      have hi : projection D ((e j).symm p) ∈ U i := hp.2
      have hb := productChart_base D hcont cover j ((e j).map_target hp.1)
      rw [(e j).right_inv hp.1] at hb
      exact ⟨hb ▸ hi, hj⟩
    refine ((hsmooth i j).mono hover).congr fun p hp => ?_
    exact productChart_transition D hcont cover i j (hover p hp)
  let C := gluedAtlas (H := ModelProd EB EF) e covered
  let C' : ChartedSpace (EB × EF) (TotalSpace D) := C
  let gl := gluedAtlas_isManifold e covered smoothOverlap
  have hgl : IsManifold 𝓘(ℝ, EB × EF) ∞ (TotalSpace D) := by
    rw [modelWithCornersSelf_prod]
    exact gl
  let := hgl
  have hcharts (i : ι) :
      ContMDiffOn 𝓘(ℝ, EB × EF) J ∞ (e i) (e i).source ∧
        ContMDiffOn J 𝓘(ℝ, EB × EF) ∞ (e i).symm (e i).target := by
    rw [modelWithCornersSelf_prod]
    apply gluedAtlas_chart_smooth J e _ i
    intro j d hd
    change ∃ k c, c ∈ atlas (ModelProd EB EF) (B × F) ∧
      (e j).trans d = (e k).trans c
    exact ⟨j, d, hd, rfl⟩
  have hπ : ContMDiff 𝓘(ℝ, EB × EF) 𝓘(ℝ, EB) ∞ (projection D) := by
    intro q
    obtain ⟨i, hi⟩ := covered q
    have he := (hcharts i).1.contMDiffAt ((e i).open_source.mem_nhds hi)
    refine (contMDiff_fst.contMDiffAt.comp q he).congr_of_eventuallyEq ?_
    filter_upwards [(e i).open_source.mem_nhds hi] with p hp
    exact (productChart_base D hcont cover i hp).symm
  let c (i : ι) : Specs.GeoEleven.BundleCharts.BundleChart
      (EB := EB) (EP := EB × EF) (EF := EF) (projection D) F :=
    { baseSet := U i
      chart := e i
      source_eq := rfl
      target_eq := rfl
      over_base := fun _ => productChart_base D hcont cover i
      smooth_toFun := (hcharts i).1
      smooth_invFun := (hcharts i).2 }
  refine ⟨hT2 inferInstance inferInstance, hSC inferInstance inferInstance, C', hgl, hπ, ?_, ?_⟩
  · rintro ⟨f⟩
    refine ⟨hπ, fun b => ?_, fun b => ?_⟩
    · obtain ⟨i, hi⟩ := cover b
      exact ⟨includeProduct D i (⟨b, hi⟩, f), rfl⟩
    · obtain ⟨i, hi⟩ := cover b
      exact ⟨c i, hi⟩
  · exact ⟨c, fun _ => rfl, productChart_inverse D hcont cover,
      fun i j _ hp => productChart_transition D hcont cover i j hp⟩

end Smooth

end GeoEleven.BundleGluing
