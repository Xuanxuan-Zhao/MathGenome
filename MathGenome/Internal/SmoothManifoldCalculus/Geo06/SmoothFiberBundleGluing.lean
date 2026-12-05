import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothFiberBundleGluing
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothAtlases
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts

namespace Geo06.SmoothFiberBundleGluing

open Set Topology Filter TopologicalSpace
open scoped Topology
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.ProductData
open Specs.Geo06.SmoothFiberBundleGluing

universe u v w

variable {B : Type u} {F : Type v} {ι : Type w} {U : ι → Set B}
variable [TopologicalSpace B] [TopologicalSpace F]
variable (D : TransitionData U F)

omit [TopologicalSpace B] [TopologicalSpace F] in
private theorem projection_include (i : ι) (x : U i × F) :
    bundleProjection D (includeProduct D i x) = x.1.val := rfl

private theorem projection_continuous : Continuous (bundleProjection D) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact continuous_sigma fun i => continuous_subtype_val.comp continuous_fst

private theorem include_continuous (i : ι) : Continuous (includeProduct D i) :=
  isQuotientMap_quotient_mk'.continuous.comp continuous_sigmaMk

omit [TopologicalSpace B] [TopologicalSpace F] in
private theorem include_injective (i : ι) : Function.Injective (includeProduct D i) := by
  rintro ⟨b, z⟩ ⟨b', z'⟩ h
  obtain ⟨_, hb, hz⟩ := Quotient.exact h
  change b.val = b'.val at hb
  cases Subtype.ext hb
  change D.change i i ⟨b, b.property, b.property⟩ z = z' at hz
  rw [D.self] at hz
  cases hz
  rfl

omit [TopologicalSpace B] [TopologicalSpace F] in
private theorem include_change (i j : ι) (b : (U i ∩ U j : Set B)) (z : F) :
    includeProduct D i (⟨b, b.property.1⟩, z) =
      includeProduct D j (⟨b, b.property.2⟩, D.change i j b z) :=
  Quotient.sound ⟨b.property.2, rfl, rfl⟩

omit [TopologicalSpace B] [TopologicalSpace F] in
private theorem include_range (i : ι) :
    range (includeProduct D i) = bundleProjection D ⁻¹' U i := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact x.1.property
  · refine Quotient.inductionOn q ?_
    rintro ⟨j, b, z⟩ hb
    have hi : b.val ∈ U i := hb
    exact ⟨(⟨b, hi⟩, D.change j i ⟨b, b.property, hi⟩ z),
      (include_change D j i ⟨b, b.property, hi⟩ z).symm⟩

private def intoAmbient (i : ι) (x : U i × F) : B × F := (x.1.val, x.2)

private theorem intoAmbient_openEmbedding (hU : ∀ i, IsOpen (U i)) (i : ι) :
    IsOpenEmbedding (intoAmbient i : U i × F → B × F) :=
  (hU i).isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id

omit [TopologicalSpace B] [TopologicalSpace F] in
private theorem intoAmbient_range (i : ι) :
    range (intoAmbient i : U i × F → B × F) = Prod.fst ⁻¹' U i := by
  ext x
  constructor
  · rintro ⟨x, rfl⟩
    exact x.1.property
  · intro hx
    exact ⟨(⟨x.1, hx⟩, x.2), rfl⟩

omit [TopologicalSpace B] [TopologicalSpace F] in
private theorem transition_apply (i j : ι) (x : B × F) (h : x.1 ∈ U i ∩ U j) :
    transition D i j x = (x.1, D.change i j ⟨x.1, h⟩ x.2) := by
  classical
  simp only [transition, dite_eq_left h]

private theorem include_openMap (hU : ∀ i, IsOpen (U i))
    (hcont : ∀ i j, ContinuousOn (transition D i j) (Prod.fst ⁻¹' (U i ∩ U j))) (i : ι) :
    IsOpenMap (includeProduct D i) := by
  intro s hs
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  apply isOpen_sigma_iff.mpr
  intro j
  -- The preimage in chart j is the transition preimage on its open overlap with i.
  let W : Set (B × F) := Prod.fst ⁻¹' (U j ∩ U i)
  have hW : IsOpen W := ((hU j).inter (hU i)).preimage continuous_fst
  have hopen := (hcont j i).isOpen_inter_preimage hW
    ((intoAmbient_openEmbedding (F := F) hU i).isOpenMap s hs)
  convert hopen.preimage (intoAmbient_openEmbedding (F := F) hU j).continuous using 1
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨hi, hb, hz⟩ := Quotient.exact he.symm
    have hb' : x.1.val = y.1.val := hb
    have hi' : x.1.val ∈ U j ∩ U i := ⟨x.1.property, hi⟩
    refine ⟨hi', ⟨y, hy, ?_⟩⟩
    change intoAmbient i y = transition D j i (intoAmbient j x)
    rw [transition_apply D j i (intoAmbient j x) hi']
    exact Prod.ext hb'.symm hz.symm
  · rintro ⟨hx, y, hy, he⟩
    change intoAmbient i y = transition D j i (intoAmbient j x) at he
    rw [transition_apply D j i (intoAmbient j x) hx] at he
    have heq : includeProduct D j x = includeProduct D i y := by
      apply Quotient.sound
      exact ⟨hx.2, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
    exact ⟨y, hy, heq.symm⟩

private theorem include_openEmbedding (hU : ∀ i, IsOpen (U i))
    (hcont : ∀ i j, ContinuousOn (transition D i j) (Prod.fst ⁻¹' (U i ∩ U j))) (i : ι) :
    IsOpenEmbedding (includeProduct D i) :=
  .of_continuous_injective_isOpenMap (include_continuous D i) (include_injective D i)
    (include_openMap D hU hcont i)

private noncomputable def quotientHomeomorph (hU : ∀ i, IsOpen (U i))
    (hcont : ∀ i j, ContinuousOn (transition D i j) (Prod.fst ⁻¹' (U i ∩ U j))) (i : ι) :
    (U i × F) ≃ₜ (bundleProjection D ⁻¹' U i : Set (TotalSpace D)) :=
  (include_openEmbedding D hU hcont i).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (include_range D i))

theorem quotientProductCharts : quotientProductChartsType.{u,v,w} := by
  intro B F ι _ _ U D hU hcover hcont
  let e := quotientHomeomorph D hU hcont
  have hOpen (i : ι) : IsOpen (bundleProjection D ⁻¹' U i) :=
    (hU i).preimage (projection_continuous D)
  refine ⟨projection_continuous D, fun i => ⟨hOpen i, e i, fun _ => rfl⟩,
    include_change D, ?_, ?_⟩
  · intro hB hF
    let := hB
    let := hF
    constructor
    intro x y hxy
    by_cases hb : bundleProjection D x = bundleProjection D y
    · obtain ⟨i, hi⟩ := hcover (bundleProjection D x)
      let x' : (bundleProjection D ⁻¹' U i : Set (TotalSpace D)) := ⟨x, hi⟩
      let y' : (bundleProjection D ⁻¹' U i : Set (TotalSpace D)) := ⟨y, show bundleProjection D y ∈ U i from hb ▸ hi⟩
      have hne : (e i).symm x' ≠ (e i).symm y' := fun h =>
        hxy (congrArg Subtype.val ((e i).symm.injective h))
      obtain ⟨s, t, hs, ht, hxs, hyt, hd⟩ := t2_separation hne
      have hEmb := include_openEmbedding D hU hcont i
      refine ⟨includeProduct D i '' s, includeProduct D i '' t,
        hEmb.isOpenMap s hs, hEmb.isOpenMap t ht, ?_, ?_, hd.image hEmb.injective.injOn (subset_univ s) (subset_univ t)⟩
      · exact ⟨_, hxs, congrArg Subtype.val ((e i).apply_symm_apply x')⟩
      · exact ⟨_, hyt, congrArg Subtype.val ((e i).apply_symm_apply y')⟩
    · obtain ⟨s, t, hs, ht, hxs, hyt, hd⟩ := t2_separation hb
      exact ⟨bundleProjection D ⁻¹' s, bundleProjection D ⁻¹' t,
        hs.preimage (projection_continuous D), ht.preimage (projection_continuous D),
        hxs, hyt, hd.preimage _⟩
  · intro hB hF
    let := hB
    let := hF
    obtain ⟨J, hJ, hcoverJ⟩ := isOpen_iUnion_countable U hU
    have : Countable J := hJ.to_subtype
    have (i : J) : SecondCountableTopology (bundleProjection D ⁻¹' U i.val : Set (TotalSpace D)) :=
      (e i).symm.isEmbedding.secondCountableTopology
    apply secondCountableTopology_of_countable_cover (U := fun i : J =>
      bundleProjection D ⁻¹' U i.val) (fun i => hOpen i)
    apply eq_univ_of_forall
    intro x
    have hx : bundleProjection D x ∈ ⋃ i, U i := mem_iUnion.mpr (hcover _)
    rw [← hcoverJ] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨hiJ, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hiJ⟩, hxi⟩

theorem exists_productPresentation : exists_productPresentationType.{u,v} := by
  intro n m a b B F _ _ S T hT
  obtain ⟨E, hTE, hET, C, P, _, hA, hC, _, hmaps⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_product_rightBoundaryless.{u,v,0} S T hT
  exact ⟨P, E, hTE, hET, C, hC, hA, hmaps.1⟩

theorem exists_product_leftBoundaryless : exists_product_leftBoundarylessType.{u,v,w} := by
  intro n m a b B F _ _ S T hS
  rw [Nat.add_comm n m]
  obtain ⟨_, _, _, _, Q, _, _, _, _, hQmaps⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_product_rightBoundaryless.{v,u,w} T S hS
  let swap : F × B ≃ₜ B × F := Homeomorph.prodComm F B
  let A := transportAtlas swap Q.smoothStructure.val
  have hQ := Q.smoothStructure.property
  have hA : IsContDiffAtlas (⊤ : ℕ∞) A :=
    Geo06.ManifoldMaps.transportAtlas_isContDiffAtlas _ _ swap hQ.1
  let : T2Space B := S.topologicalManifold.hausdorff
  let : T2Space F := T.topologicalManifold.hausdorff
  let : SecondCountableTopology B := S.topologicalManifold.secondCountable
  let : SecondCountableTopology F := T.topologicalManifold.secondCountable
  let P : SmoothManifold (m + n) (productKind m b n .euclidean) (B × F) :=
    ⟨⟨inferInstance, inferInstance, A, hA.1⟩,
      ⟨maximalExtension (⊤ : ℕ∞) A, Geo06.SmoothAtlases.maximalExtension_isMaximal hA⟩⟩
  have hQmax : maximalExtension (⊤ : ℕ∞) Q.smoothStructure.val = Q.smoothStructure.val :=
    hQ.2 _ (Geo06.SmoothAtlases.maximalExtension_isContDiffAtlas hQ.1)
      (Geo06.SmoothAtlases.subset_maximalExtension hQ.1)
  obtain ⟨hf, hg⟩ := Geo06.ManifoldMaps.transportAtlas_maps _ _ swap hQ.1
  have hForward : IsSmoothMap Q P swap := by
    change ManifoldSmooth Q.smoothStructure.val (maximalExtension (⊤ : ℕ∞) A) swap
    rw [← hQmax]
    exact (Geo06.ManifoldMaps.manifoldContDiff_maximalExtension_iff _ _ _ hQ.1 hA _).mpr hf
  have hBackward : IsSmoothMap P Q swap.symm := by
    change ManifoldSmooth (maximalExtension (⊤ : ℕ∞) A) Q.smoothStructure.val swap.symm
    rw [← hQmax]
    exact (Geo06.ManifoldMaps.manifoldContDiff_maximalExtension_iff _ _ _ hA hQ.1 _).mpr hg
  have hFst : IsSmoothMap P S Prod.fst :=
    Geo06.ManifoldMaps.manifoldContDiff_comp _ _ _ _ hQ.1.1 _ _ hBackward hQmaps.2.1
  have hSnd : IsSmoothMap P T Prod.snd :=
    Geo06.ManifoldMaps.manifoldContDiff_comp _ _ _ _ hQ.1.1 _ _ hBackward hQmaps.1
  refine ⟨P, hFst, hSnd, ?_⟩
  intro d c X _ R f
  have hP := P.smoothStructure.property.1.1
  constructor
  · intro h
    exact ⟨Geo06.ManifoldMaps.manifoldContDiff_comp _ _ _ _ hP _ _ h hFst,
      Geo06.ManifoldMaps.manifoldContDiff_comp _ _ _ _ hP _ _ h hSnd⟩
  · rintro ⟨hfst, hsnd⟩
    have h : IsSmoothMap R Q (swap.symm ∘ f) :=
      (hQmaps.2.2 R (swap.symm ∘ f)).mpr ⟨hsnd, hfst⟩
    have hcomp : IsSmoothMap R P (swap ∘ (swap.symm ∘ f)) :=
      Geo06.ManifoldMaps.manifoldContDiff_comp _ _ _ _ hQ.1.1 _ _ h hForward
    have heq : swap ∘ (swap.symm ∘ f) = f := funext fun x => swap.apply_symm_apply (f x)
    rwa [heq] at hcomp

section Trivializations

variable (hU : ∀ i, IsOpen (U i))
variable (hcont : ∀ i j, ContinuousOn (transition D i j) (Prod.fst ⁻¹' (U i ∩ U j)))

private noncomputable def productChart (i : ι) (hi : Nonempty (U i × F)) :
    OpenPartialHomeomorph (TotalSpace D) (B × F) :=
  letI := hi
  ((include_openEmbedding D hU hcont i).toOpenPartialHomeomorph _).symm.trans
    ((intoAmbient_openEmbedding (F := F) hU i).toOpenPartialHomeomorph _)

private theorem productChart_source (i : ι) (hi : Nonempty (U i × F)) :
    (productChart D hU hcont i hi).source = bundleProjection D ⁻¹' U i := by
  have := hi
  simp only [productChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    preimage_univ, inter_univ, include_range]

private theorem productChart_target (i : ι) (hi : Nonempty (U i × F)) :
    (productChart D hU hcont i hi).target = Prod.fst ⁻¹' U i := by
  have := hi
  simp only [productChart, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    preimage_univ, inter_univ, intoAmbient_range]

private theorem productChart_include (i : ι) (hi : Nonempty (U i × F)) (x : U i × F) :
    productChart D hU hcont i hi (includeProduct D i x) = intoAmbient i x := by
  have := hi
  simp only [productChart, OpenPartialHomeomorph.trans_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv, IsOpenEmbedding.toOpenPartialHomeomorph_apply]

private theorem productChart_base (i : ι) (hi : Nonempty (U i × F))
    {q : TotalSpace D} (hq : q ∈ (productChart D hU hcont i hi).source) :
    (productChart D hU hcont i hi q).1 = bundleProjection D q := by
  rw [productChart_source, ← include_range D i] at hq
  obtain ⟨x, rfl⟩ := hq
  rw [productChart_include, projection_include]
  rfl

private theorem productChart_change (i j : ι) (hi : Nonempty (U i × F)) (hj : Nonempty (U j × F))
    {q : TotalSpace D} (hqi : q ∈ (productChart D hU hcont i hi).source)
    (hqj : q ∈ (productChart D hU hcont j hj).source) :
    (productChart D hU hcont i hi q).1 ∈ U i ∩ U j ∧
      transition D i j (productChart D hU hcont i hi q) = productChart D hU hcont j hj q := by
  rw [productChart_source, ← include_range D i] at hqi
  obtain ⟨⟨b, z⟩, rfl⟩ := hqi
  rw [productChart_source] at hqj
  have hbj : b.val ∈ U j := hqj
  rw [productChart_include]
  refine ⟨⟨b.property, hbj⟩, ?_⟩
  rw [transition_apply D i j _ (show b.val ∈ U i ∩ U j from ⟨b.property, hbj⟩)]
  rw [include_change D i j ⟨b, b.property, hbj⟩ z, productChart_include]
  rfl

end Trivializations

section LocalExtensions

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {d : ℕ} {k : ModelKind}

/-- Pull a smooth overlap germ back through the inverse of the lifted source chart. -/
private theorem smoothOn_modelTransition
    {e f : OpenPartialHomeomorph Y X} {c c' : ModelChart d k X} {g : X → X}
    (hg : ∀ q ∈ e.source ∩ f.source, g (e q) = f q)
    (hlocal : ∀ q ∈ e.source ∩ f.source,
      e q ∈ c.source → g (e q) ∈ c'.source →
      ChartContDiffAt (⊤ : ℕ∞) c c' g (e q)) :
    let t := (e.trans c).symm.trans (f.trans c')
    ContDiffOnModel (⊤ : ℕ∞) t t.source := by
  intro t x hx
  let a := e.trans c
  let b := f.trans c'
  have ha : x ∈ a.target := hx.1
  have hb : a.symm x ∈ b.source := hx.2
  have hs : a.symm x ∈ e.source ∩ f.source := ⟨(a.map_target ha).1, hb.1⟩
  have hc' : g (e (a.symm x)) ∈ c'.source := (hg _ hs).symm ▸ hb.2
  obtain ⟨V, hV, hxV, G, hG, hEq⟩ := hlocal (a.symm x) hs (a.map_target ha).2 hc'
  change (c (e (a.symm x))).val ∈ V at hxV
  change (a (a.symm x)).val ∈ V at hxV
  rw [a.right_inv ha] at hxV
  have hcont := (e.continuousAt hs.1).comp (a.continuousAt_symm ha)
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.mp (hEq.comp_tendsto hcont)
  obtain ⟨O, hO, hWO⟩ := isOpen_induced_iff.mp hWo
  have hsmall (y : ModelSpace d k) (hy : y.val ∈ O) : y ∈ W :=
    hWO ▸ (show y ∈ Subtype.val ⁻¹' O from hy)
  refine ⟨V ∩ O, hV.inter hO, ⟨hxV, ?_⟩, G, hG.mono inter_subset_left, ?_⟩
  · exact (show x ∈ Subtype.val ⁻¹' O from hWO.symm ▸ hxW)
  · intro y hy hyVO
    have hay : y ∈ a.target := hy.1
    have hby : a.symm y ∈ b.source := hy.2
    have h := hW y (hsmall y hyVO.2)
    change G (a (a.symm y)).val = (c' (g (e (a.symm y)))).val at h
    rw [a.right_inv hay, hg _ ⟨(a.map_target hay).1, hby.1⟩] at h
    exact h

private theorem chartId_of_compatible {c d' : ModelChart d k X} {x : X}
    (h : ContDiffCompatible (⊤ : ℕ∞) c d') (hc : x ∈ c.source) (hd : x ∈ d'.source) :
    ChartContDiffAt (⊤ : ℕ∞) c d' id x := by
  have hx : c x ∈ (c.symm.trans d').source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨c.map_source hc, show c.symm (c x) ∈ d'.source by rwa [c.left_inv hc]⟩
  obtain ⟨V, hV, hxV, G, hG, hEq⟩ := h.1 (c x) hx
  refine ⟨V, hV, hxV, G, hG, ?_⟩
  have hnear := ((continuous_subtype_val.continuousAt).comp (c.continuousAt hc))
    (hV.mem_nhds hxV)
  filter_upwards [c.open_source.mem_nhds hc, d'.open_source.mem_nhds hd, hnear] with y hy hy' hyV
  have hT : c y ∈ (c.symm.trans d').source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨c.map_source hy, show c.symm (c y) ∈ d'.source by rwa [c.left_inv hy]⟩
  have hh := hEq (c y) hT hyV
  change G (c y).val = (d' (c.symm (c y))).val at hh
  rwa [c.left_inv hy] at hh

private theorem compose_chart_germs
    {n m l : ℕ} {a b c : ModelKind}
    {e : ModelChart n a X} {d' : ModelChart m b Y} {g' : ModelChart l c Z}
    {f : X → Y} {g : Y → Z} {x : X}
    (hfc : ContinuousAt f x)
    (hf : ChartContDiffAt (⊤ : ℕ∞) e d' f x)
    (hg : ChartContDiffAt (⊤ : ℕ∞) d' g' g (f x)) :
    ChartContDiffAt (⊤ : ℕ∞) e g' (g ∘ f) x := by
  obtain ⟨V, hV, hxV, F, hF, hEF⟩ := hf
  obtain ⟨W, hW, hxW, G, hG, hEG⟩ := hg
  have hopen : IsOpen (V ∩ F ⁻¹' W) := hF.continuousOn.isOpen_inter_preimage hV hW
  refine ⟨V ∩ F ⁻¹' W, hopen, ⟨hxV, ?_⟩, G ∘ F,
    hG.comp (hF.mono inter_subset_left) (fun _ hy => hy.2), ?_⟩
  · change F (e x).val ∈ W
    rw [hEF.eq_of_nhds]
    exact hxW
  · filter_upwards [hEF, hEG.comp_tendsto hfc] with y hyF hyG
    change G (F (e y).val) = (g' (g (f y))).val
    exact (congrArg G hyF).trans hyG

end LocalExtensions

section SmoothTrivializations

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ} {k : ModelKind}
variable {A : Set (ModelChart d k X)} {C : Set (ModelChart d k Y)}
variable (e : OpenPartialHomeomorph Y X)
variable (hC : IsContDiffAtlas (⊤ : ℕ∞) C)
variable (hlift : ∀ c ∈ A, e.trans c ∈ C)

include hC hlift in
private theorem productChart_smooth :
    ManifoldSmoothOn C A e e.source := by
  intro x hx
  refine ⟨e.continuousAt hx, ?_⟩
  intro c hc d' hd hcx hdx
  exact chartId_of_compatible (hC.2 c hc (e.trans d') (hlift d' hd)) hcx ⟨hx, hdx⟩

include hC hlift in
private theorem productChart_symm_smooth :
    ManifoldSmoothOn A C e.symm e.target := by
  intro x hx
  refine ⟨e.continuousAt_symm hx, ?_⟩
  intro c hc d' hd hcx hdx
  have hs : e.symm x ∈ (e.trans c).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨e.map_target hx, show e (e.symm x) ∈ c.source by rwa [e.right_inv hx]⟩
  obtain ⟨W, hW, hxW, G, hG, hEq⟩ :=
    chartId_of_compatible (hC.2 (e.trans c) (hlift c hc) d' hd) hs hdx
  change (c (e (e.symm x))).val ∈ W at hxW
  rw [e.right_inv hx] at hxW
  refine ⟨W, hW, hxW, G, hG, ?_⟩
  filter_upwards [hEq.comp_tendsto (e.continuousAt_symm hx), e.open_target.mem_nhds hx]
    with y hy hy'
  change G (c (e (e.symm y))).val = (d' (e.symm y)).val at hy
  rwa [e.right_inv hy'] at hy

end SmoothTrivializations

theorem exists_smoothFiberBundle_of_product : exists_smoothFiberBundle_of_productType.{u,v,w} := by
  intro n m a b k B F ι _ _ S T U D hU hcover P hfst hD
  have hcont (i j : ι) :
      ContinuousOn (transition D i j) (Prod.fst ⁻¹' (U i ∩ U j)) :=
    fun x hx => (hD.1 i j x hx).1.continuousWithinAt
  obtain ⟨hprojection, hhomeo, hchange, ht2, hsc⟩ :=
    quotientProductCharts D hU hcover hcont
  let e := productChart D hU hcont
  -- Each ordinary chart is a product chart composed with a local trivialization.
  let A : Set (ModelChart (n + m) k (TotalSpace D)) :=
    {f | ∃ (i : ι) (hi : Nonempty (U i × F)), ∃ c, c ∈ P.smoothStructure.val ∧ f = (e i hi).trans c}
  have localChart (q : TotalSpace D) : ∃ (i : ι) (hi : Nonempty (U i × F)), q ∈ (e i hi).source := by
    obtain ⟨i, hi⟩ := hcover (bundleProjection D q)
    have hq : q ∈ range (includeProduct D i) := (include_range D i).symm ▸ hi
    obtain ⟨x, _⟩ := hq
    refine ⟨i, ⟨x⟩, ?_⟩
    rwa [productChart_source]
  have hCover : IsAtlas A := by
    intro q
    obtain ⟨i, hi, hqi⟩ := localChart q
    obtain ⟨c, hc, hqc⟩ := P.smoothStructure.property.1.1 (e i hi q)
    exact ⟨(e i hi).trans c, ⟨i, hi, c, hc, rfl⟩, ⟨hqi, hqc⟩⟩
  have hChange (i j : ι) (hi : Nonempty (U i × F)) (hj : Nonempty (U j × F))
      {c d : ModelChart (n + m) k (B × F)}
      (hc : c ∈ P.smoothStructure.val) (hd : d ∈ P.smoothStructure.val) :
      let t := ((e i hi).trans c).symm.trans ((e j hj).trans d)
      ContDiffOnModel (⊤ : ℕ∞) t t.source := by
    refine smoothOn_modelTransition (g := transition D i j)
      (fun q hq => (productChart_change D hU hcont i j hi hj hq.1 hq.2).2) ?_
    intro q hq
    have hq' := productChart_change D hU hcont i j hi hj hq.1 hq.2
    intro hqc hqd
    exact (hD.1 i j _ hq'.1).2 c hc d hd hqc hqd
  have hA : IsContDiffAtlas (⊤ : ℕ∞) A := by
    refine ⟨hCover, ?_⟩
    rintro _ ⟨i, hi, c, hc, rfl⟩ _ ⟨j, hj, d, hd, rfl⟩
    refine ⟨hChange i j hi hj hc hd, ?_⟩
    exact hChange j i hj hi hd hc
  let R : SmoothManifold (n + m) k (TotalSpace D) :=
    ⟨⟨ht2 S.topologicalManifold.hausdorff T.topologicalManifold.hausdorff,
      hsc S.topologicalManifold.secondCountable T.topologicalManifold.secondCountable,
      A, hCover⟩, ⟨maximalExtension (⊤ : ℕ∞) A, Geo06.SmoothAtlases.maximalExtension_isMaximal hA⟩⟩
  have hlift (i : ι) (hi : Nonempty (U i × F)) :
      ∀ c ∈ P.smoothStructure.val, (e i hi).trans c ∈ R.smoothStructure.val := by
    intro c hc
    exact Geo06.SmoothAtlases.subset_maximalExtension hA ⟨i, hi, c, hc, rfl⟩
  have hforward (i : ι) (hi : Nonempty (U i × F)) :
      ManifoldSmoothOn R.smoothStructure.val P.smoothStructure.val (e i hi) (e i hi).source :=
    productChart_smooth _ R.smoothStructure.property.1 (hlift i hi)
  refine ⟨R, rfl, ?_, ?_, hchange, ?_⟩
  · intro q
    refine ⟨hprojection.continuousAt, ?_⟩
    intro c hc d hd hqc hqd
    obtain ⟨i, hi, hqi⟩ := localChart q
    obtain ⟨p, hp, hqp⟩ := P.smoothStructure.property.1.1 (e i hi q)
    have heq := productChart_base D hU hcont i hi hqi
    have hlocal := compose_chart_germs (hforward i hi q hqi).1
      ((hforward i hi q hqi).2 c hc p hp hqc hqp)
      ((hfst (e i hi q)).2 p hp d hd hqp (heq.symm ▸ hqd))
    obtain ⟨W, hW, hxW, G, hG, hEq⟩ := hlocal
    refine ⟨W, hW, hxW, G, hG, ?_⟩
    filter_upwards [hEq, (e i hi).open_source.mem_nhds hqi] with y hy hy'
    change G (c y).val = (d ((e i hi y).1)).val at hy
    rwa [productChart_base D hU hcont i hi hy'] at hy
  · rintro ⟨z⟩ x
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨includeProduct D i (⟨x, hi⟩, z), projection_include D i _⟩
  · intro i
    refine ⟨(hhomeo i).1, (hhomeo i).2, ?_⟩
    cases isEmpty_or_nonempty (U i × F) with
    | inl h => exact Or.inl h
    | inr hi =>
      refine Or.inr ⟨e i hi, productChart_source D hU hcont i hi,
        productChart_target D hU hcont i hi, fun _ => productChart_base D hU hcont i hi,
        ?_, hforward i hi, productChart_symm_smooth _ R.smoothStructure.property.1 (hlift i hi)⟩
      intro x
      have hx : includeProduct D i x ∈ (e i hi).source := by
        rw [productChart_source]
        exact x.1.property
      have he := (e i hi).left_inv hx
      change (e i hi).symm (productChart D hU hcont i hi (includeProduct D i x)) = _ at he
      rwa [productChart_include] at he

theorem exists_smoothFiberBundle : exists_smoothFiberBundleType.{u,v,w} := by
  intro n m a b B F ι _ _ S T _ U D hU hcover P hP hD
  obtain ⟨_, _, _, _, _, _, hfst⟩ := hP
  exact exists_smoothFiberBundle_of_product S T D hU hcover P hfst hD

theorem exists_smoothFiberBundle_leftBoundaryless :
    exists_smoothFiberBundle_leftBoundarylessType.{u,v,w} := by
  intro n m a b B F ι _ _ S T hS
  obtain ⟨P, hP⟩ := exists_product_leftBoundaryless.{u,v,w} S T hS
  refine ⟨P, hP, ?_⟩
  intro U D hU hcover hD
  exact exists_smoothFiberBundle_of_product S T D hU hcover P hP.1 hD

end Geo06.SmoothFiberBundleGluing
