import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleSections
import Mathlib.LinearAlgebra.Basis.Basic

namespace Geo06.SmoothBundleSections

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.ProductData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.FrameData
  Bundle Module Set Filter
open scoped Topology

universe u v w z

section Germs

variable {X : Type*} [TopologicalSpace X] {n m l : ℕ}
    {i : X → Euclidean n} {f : X → Euclidean m} {g : X → Euclidean l} {x : X}

/-- Compose genuine ambient extensions on the open set where both are defined. -/
private theorem composeExtension (hg : LocalCoordinateExtension ⊤ f g x)
    (hf : LocalCoordinateExtension ⊤ i f x) : LocalCoordinateExtension ⊤ i g x := by
  obtain ⟨U, hU, hxU, F, hF, heF⟩ := hf
  obtain ⟨V, hV, hxV, G, hG, heG⟩ := hg
  refine ⟨U ∩ F ⁻¹' V, hF.continuousOn.isOpen_inter_preimage hU hV,
    ⟨hxU, ?_⟩, G ∘ F, hG.comp (hF.mono inter_subset_left) (fun _ hy => hy.2), ?_⟩
  · change F (i x) ∈ V
    rw [heF.eq_of_nhds]
    exact hxV
  · exact (heF.fun_comp G).trans heG

private theorem pullbackExtension {Y : Type*} [TopologicalSpace Y] {y : Y} {h : Y → X}
    (hf : LocalCoordinateExtension ⊤ i f (h y)) (hh : ContinuousAt h y) :
    LocalCoordinateExtension ⊤ (i ∘ h) (f ∘ h) y := by
  obtain ⟨U, hU, hx, F, hF, he⟩ := hf
  exact ⟨U, hU, hx, F, hF, he.comp_tendsto hh⟩

private theorem transitionExtension {a : ModelKind} {c d : ModelChart n a X}
    (h : ContDiffCompatible ⊤ c d) (hc : x ∈ c.source) (hd : x ∈ d.source) :
    ChartContDiffAt ⊤ c d id x := by
  have inTransition {y : X} (hyc : y ∈ c.source) (hyd : y ∈ d.source) :
      c y ∈ (c.symm.trans d).source := by
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨c.map_source hyc, by simpa only [c.left_inv hyc] using hyd⟩
  obtain ⟨U, hU, hxU, F, hF, heq⟩ := h.1 (c x) (inTransition hc hd)
  refine ⟨U, hU, hxU, F, hF, ?_⟩
  filter_upwards [c.open_source.mem_nhds hc, d.open_source.mem_nhds hd,
    ((continuous_subtype_val.continuousAt.comp (c.continuousAt hc)).preimage_mem_nhds
      (hU.mem_nhds hxU))] with y hyc hyd hyU
  simpa only [OpenPartialHomeomorph.trans_apply, c.left_inv hyc, id_eq] using
    heq (c y) (inTransition hyc hyd) hyU

end Germs

namespace VectorSmoothAt

variable {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
  {A : Set (ModelChart n a X)} {V : Type v} {W : Type w}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : X → V} {g : X → W} {x : X}

private theorem congr (hf : VectorSmoothAt A f x) {g : X → V}
    (h : f =ᶠ[𝓝 x] g) : VectorSmoothAt A g x := by
  refine ⟨hf.1.congr_of_eventuallyEq h.symm, ?_⟩
  intro c hc hx
  obtain ⟨U, hU, hxU, F, hF, he⟩ := hf.2 c hc hx
  exact ⟨U, hU, hxU, F, hF, he.trans h⟩

private theorem const (A : Set (ModelChart n a X)) (v : V) (x : X) :
    VectorSmoothAt A (fun _ => v) x :=
  ⟨continuousAt_const, fun _ _ _ =>
    ⟨univ, isOpen_univ, mem_univ _, fun _ => v, contDiffOn_const, Filter.EventuallyEq.rfl⟩⟩

private theorem postcompOn (hf : VectorSmoothAt A f x) {h : V → W} {s : Set V}
    (hs : IsOpen s) (hx : f x ∈ s) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h s) :
    VectorSmoothAt A (fun y => h (f y)) x := by
  refine ⟨(hh.continuousOn.continuousAt (hs.mem_nhds hx)).comp hf.1, ?_⟩
  intro c hc hxc
  obtain ⟨U, hU, hxU, F, hF, he⟩ := hf.2 c hc hxc
  refine ⟨U ∩ F ⁻¹' s, hF.continuousOn.isOpen_inter_preimage hU hs,
    ⟨hxU, ?_⟩, h ∘ F, hh.comp (hF.mono inter_subset_left) (fun _ hz => hz.2), ?_⟩
  · change F (c x).val ∈ s
    rw [he.eq_of_nhds]
    exact hx
  · exact he.fun_comp h

private theorem postcomp (hf : VectorSmoothAt A f x) {h : V → W}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) : VectorSmoothAt A (fun y => h (f y)) x :=
  postcompOn hf isOpen_univ (mem_univ _) hh.contDiffOn

private theorem prod (hf : VectorSmoothAt A f x) (hg : VectorSmoothAt A g x) :
    VectorSmoothAt A (fun y => (f y, g y)) x := by
  refine ⟨hf.1.prodMk hg.1, ?_⟩
  intro c hc hx
  obtain ⟨U, hU, hxU, F, hF, heF⟩ := hf.2 c hc hx
  obtain ⟨T, hT, hxT, G, hG, heG⟩ := hg.2 c hc hx
  refine ⟨U ∩ T, hU.inter hT, ⟨hxU, hxT⟩, fun z => (F z, G z),
    (hF.mono inter_subset_left).prodMk (hG.mono inter_subset_right), ?_⟩
  filter_upwards [heF, heG] with y hy hy'
  exact Prod.ext hy hy'

private theorem pi {κ : Type*} [Fintype κ] {f : X → κ → V}
    (hf : ∀ j, VectorSmoothAt A (fun y => f y j) x) : VectorSmoothAt A f x := by
  classical
  refine ⟨continuousAt_pi.mpr (fun j => (hf j).1), ?_⟩
  intro c hc hx
  choose U hU hxU F hF he using fun j => (hf j).2 c hc hx
  refine ⟨⋂ j, U j, isOpen_iInter_of_finite hU, mem_iInter.mpr hxU,
    fun z j => F j z, contDiffOn_pi.mpr (fun j => (hF j).mono (iInter_subset _ j)), ?_⟩
  filter_upwards [Filter.eventually_all.mpr he] with y hy
  exact funext hy

private theorem clm_apply {f : X → V →L[ℝ] W} {g : X → V}
    (hf : VectorSmoothAt A f x) (hg : VectorSmoothAt A g x) :
    VectorSmoothAt A (fun y => f y (g y)) x :=
  postcomp (prod hf hg) (contDiff_fst.clm_apply contDiff_snd)

private theorem sum {κ : Type*} [Fintype κ] {f : κ → X → V}
    (hf : ∀ j, VectorSmoothAt A (f j) x) :
    VectorSmoothAt A (fun y => ∑ j, f j y) x := by
  exact postcomp (pi hf) (ContDiff.sum (fun j _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => V) j).contDiff))

/-- Inversion is used only on the open set of invertible operators. -/
private theorem inverse [CompleteSpace V] {f : X → V →L[ℝ] W}
    (hf : VectorSmoothAt A f x) (hinv : (f x).IsInvertible) :
    VectorSmoothAt A (fun y => ContinuousLinearMap.inverse (f y)) x := by
  apply postcompOn hf ContinuousLinearMap.isOpen_setOfPred_isInvertible hinv
  intro L hL
  exact hL.contDiffAt_map_inverse.contDiffWithinAt

/-- Vector-valued functions compose with chart-smooth maps. -/
private theorem comp {m : ℕ} {b : ModelKind} {Y : Type w} [TopologicalSpace Y]
    {C : Set (ModelChart m b Y)} {g : X → Y} {f : Y → V}
    (hC : IsAtlas C) (hf : VectorSmoothAt C f (g x))
    (hg : ManifoldSmoothAt A C g x) : VectorSmoothAt A (fun y => f (g y)) x := by
  refine ⟨hf.1.comp hg.1, ?_⟩
  intro c hc hx
  obtain ⟨d, hd, hgd⟩ := hC (g x)
  obtain ⟨U, hU, hxU, G, hG, heG⟩ := hg.2 c hc d hd hx hgd
  obtain ⟨T, hT, hxT, F, hF, heF⟩ := hf.2 d hd hgd
  refine ⟨U ∩ G ⁻¹' T, hG.continuousOn.isOpen_inter_preimage hU hT,
    ⟨hxU, ?_⟩, F ∘ G, hF.comp (hG.mono inter_subset_left) (fun _ hy => hy.2), ?_⟩
  · change G (c x).val ∈ T
    rw [heG.eq_of_nhds]
    exact hxT
  · exact (heG.fun_comp F).trans (heF.comp_tendsto hg.1)

end VectorSmoothAt

/-- Extend by zero only to supply total functions; assertions are local in U. -/
private noncomputable def totalize {X : Type u} {V : Type v} [Zero V]
    {U : Set X} (f : U → V) (x : X) : V := by
  classical
  exact if h : x ∈ U then f ⟨x, h⟩ else 0

private theorem totalize_of_mem {X : Type u} {V : Type v} [Zero V]
    {U : Set X} (f : U → V) (x : X) (hx : x ∈ U) : totalize f x = f ⟨x, hx⟩ := by
  unfold totalize
  rw [dite_eq_left hx]

/-- Reflection through the open-subspace inclusion preserves the full extension
convention, rather than merely derivatives within the subspace. -/
private theorem VectorSmoothAt.extendByZero {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Set (ModelChart n a X)} {U : Set X} (hU : IsOpen U)
    {f : U → V} {p : U} (hf : VectorSmoothAt (openSubsetAtlas A U hU) f p) :
    VectorSmoothAt A (totalize f) p.val := by
  refine ⟨hU.isOpenEmbedding_subtypeVal.continuousAt_iff.mp ?_, ?_⟩
  · simpa only [Function.comp_def, totalize_of_mem f _ (Subtype.property _)] using hf.1
  · intro c hc hp
    let d := c.subtypeRestr (s := ⟨U, hU⟩) ⟨p⟩
    obtain ⟨W, hW, hpW, F, hF, heF⟩ := hf.2 d ⟨⟨p⟩, c, hc, rfl⟩ (by simpa [d] using hp)
    refine ⟨W, hW, hpW, F, hF, ?_⟩
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq p]
    change ∀ᶠ y : U in 𝓝 p, F (c y.val).val = totalize f y.val
    change (fun y : U => F (c y.val).val) =ᶠ[𝓝 p] f at heF
    filter_upwards [heF] with y hy
    rw [totalize_of_mem f y.val y.property]
    exact hy

section BundleCoordinates

variable {n r : ℕ} {a k : ModelKind} {M : Type u} [TopologicalSpace M]
  {E : M → Type w} [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (C : ProductCoordinates n a r .euclidean k)
  (e : Trivialization (Euclidean r) (TotalSpace.proj (F := Euclidean r) (E := E)))
  (c : ModelChart n a M)

private theorem productFiberChart_source :
    (productChart C c (fiberChart r)).source = c.source ×ˢ univ := by
  have hf : (fiberChart r).source = univ := rfl
  simp [productChart, hf]

private theorem mem_bundleChart_source (q : TotalSpace (Euclidean r) E) :
    q ∈ (bundleChart C e c).source ↔ q.proj ∈ e.baseSet ∧ q.proj ∈ c.source := by
  change (q ∈ e.source ∧ e q ∈ (productChart C c (fiberChart r)).source) ↔ _
  rw [productFiberChart_source]
  constructor
  · rintro ⟨hq, hc⟩
    exact ⟨e.mem_source.mp hq, e.coe_fst hq ▸ hc.1⟩
  · rintro ⟨hq, hc⟩
    exact ⟨e.mem_source.mpr hq, ⟨(e.coe_fst' hq).symm ▸ hc, mem_univ _⟩⟩

private theorem productFiberChart_val (p : M × Euclidean r) :
    ((productChart C c (fiberChart r)) p).val = C.linearEquiv ((c p.1).val, p.2) := rfl

private theorem bundleChart_val (q : TotalSpace (Euclidean r) E) (hq : q.proj ∈ e.baseSet) :
    ((bundleChart C e c) q).val = C.linearEquiv ((c q.proj).val, (e q).2) := by
  change C.linearEquiv ((c (e q).1).val, (e q).2) = _
  rw [e.coe_fst' hq]

end BundleCoordinates

section Bundle

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E)

/-- The linear coordinates on a fiber are induced by the given trivialization. -/
private noncomputable def fiberCoordinates (i : ι) (p : M) (hp : p ∈ B.baseSet i) :
    E p ≃ₗ[ℝ] Euclidean r := by
  letI := B.linear i
  exact (B.trivialization i).linearEquivAt ℝ p ((B.trivialization_baseSet i).symm ▸ hp)

private theorem fiberCoordinates_apply (i : ι) (p : M) (hp : p ∈ B.baseSet i) (v : E p) :
    fiberCoordinates B i p hp v = ((B.trivialization i) ⟨p, v⟩).2 := rfl

private theorem baseSet_open (i : ι) : IsOpen (B.baseSet i) :=
  B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet

private theorem subtype_val_smoothAt {U : Set M} (hU : IsOpen U) (p : U) :
    ManifoldSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
      S.smoothStructure.val (Subtype.val : U → M) p := by
  refine ⟨continuousAt_subtype_val, ?_⟩
  rintro _ ⟨hne, c, hc, rfl⟩ d hd hp hpd
  have hpc : p.val ∈ c.source := by simpa using hp
  exact pullbackExtension
    (transitionExtension (S.smoothStructure.property.1.2 c hc d hd) hpc hpd)
    continuousAt_subtype_val

/-- Recover continuity through the inverse trivialization, then use the bundle
chart for each source chart. A target transition gives the test in any chart. -/
private theorem smoothAt_from_trivialization {d : ℕ} {k : ModelKind}
    {X : Type z} [TopologicalSpace X] {A : Set (ModelChart d k X)}
    {h : X → M} {v : X → Euclidean r} {f : X → TotalSpace (Euclidean r) E} {x : X}
    (i : ι) (hi : h x ∈ B.baseSet i)
    (hh : ManifoldSmoothAt A S.smoothStructure.val h x) (hv : VectorSmoothAt A v x)
    (hproj : ∀ y, (f y).proj = h y)
    (hcoord : (fun y => ((B.trivialization i) (f y)).2) =ᶠ[𝓝 x] v) :
    ManifoldSmoothAt A B.totalManifold.smoothStructure.val f x := by
  let e := B.trivialization i
  have hi' : h x ∈ e.baseSet := (B.trivialization_baseSet i).symm ▸ hi
  have hev : ∀ᶠ y in 𝓝 x, h y ∈ e.baseSet := hh.1.preimage_mem_nhds (e.open_baseSet.mem_nhds hi')
  have hcont : ContinuousAt f x := by
    have hecont : ContinuousAt e.toOpenPartialHomeomorph.symm (h x, v x) :=
      e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.mpr hi')
    apply (hecont.comp (f := fun y => (h y, v y)) (x := x) (hh.1.prodMk hv.1)).congr_of_eventuallyEq
    filter_upwards [hev, hcoord] with y hy hy'
    have hye : f y ∈ e.source := e.mem_source.mpr ((hproj y).symm ▸ hy)
    have heq : (h y, v y) = e (f y) :=
      Prod.ext ((hproj y).symm.trans (e.coe_fst hye).symm) hy'.symm
    change f y = e.toOpenPartialHomeomorph.symm (h y, v y)
    rw [heq]
    exact (e.toOpenPartialHomeomorph.left_inv hye).symm
  obtain ⟨d, hd, hxd⟩ := S.smoothStructure.property.1.1 (h x)
  let t := bundleChart B.coordinates e d
  have ht : t ∈ B.totalManifold.smoothStructure.val := B.chart_mem i d hd
  have hxt : f x ∈ t.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨(hproj x).symm ▸ hi', (hproj x).symm ▸ hxd⟩
  refine ⟨hcont, ?_⟩
  intro c hc target htarget hxc hfx
  have hlocal : ChartContDiffAt ⊤ c t f x := by
    obtain ⟨U, hU, hxU, G, hG, heG⟩ := hh.2 c hc d hd hxc hxd
    obtain ⟨T, hT, hxT, F, hF, heF⟩ := hv.2 c hc hxc
    refine ⟨U ∩ T, hU.inter hT, ⟨hxU, hxT⟩, fun z => B.coordinates.linearEquiv (G z, F z),
      B.coordinates.linearEquiv.contDiff.contDiffOn.comp
        ((hG.mono inter_subset_left).prodMk (hF.mono inter_subset_right)) (mapsTo_univ _ _), ?_⟩
    filter_upwards [heG, heF, hev, hcoord] with y hy hy' hyi hycoord
    change B.coordinates.linearEquiv (G (c y).val, F (c y).val) =
      ((bundleChart B.coordinates e d) (f y)).val
    rw [bundleChart_val B.coordinates e d (f y) ((hproj y).symm ▸ hyi), hproj y]
    exact congrArg B.coordinates.linearEquiv (Prod.ext hy (hy'.trans hycoord.symm))
  have htransition := transitionExtension
    (B.totalManifold.smoothStructure.property.1.2 t ht target htarget) hxt hfx
  have hchange := pullbackExtension (i := fun q => (t q).val)
    (f := fun q => (target q).val) (h := f) htransition hcont
  exact composeExtension hchange hlocal

private theorem trivialAtlas_covers : IsAtlas (trivialAtlas B) := by
  intro q
  obtain ⟨c, hc, hqc⟩ := S.smoothStructure.property.1.1 q.1
  refine ⟨productChart B.coordinates c (fiberChart r),
    ⟨c, hc, fiberChart r, mem_singleton _, rfl⟩, ?_⟩
  rw [productFiberChart_source]
  exact ⟨hqc, mem_univ _⟩

private theorem trivialAtlas_fst_smooth : ManifoldSmooth (trivialAtlas B)
    S.smoothStructure.val (Prod.fst : M × Euclidean r → M) := by
  intro q
  refine ⟨continuous_fst.continuousAt, ?_⟩
  rintro _ ⟨c, hc, e, (rfl : e = fiberChart r), rfl⟩ d hd hqc hqd
  have hcq : q.1 ∈ c.source := (productFiberChart_source B.coordinates c ▸ hqc).1
  have hproj : LocalCoordinateExtension ⊤
      (fun y => ((productChart B.coordinates c (fiberChart r)) y).val)
      (fun y => (c y.1).val) q := by
    refine ⟨univ, isOpen_univ, mem_univ _, fun z => (B.coordinates.linearEquiv.symm z).1,
      B.coordinates.linearEquiv.symm.contDiff.fst.contDiffOn, ?_⟩
    exact Eventually.of_forall fun y =>
      congrArg Prod.fst (B.coordinates.linearEquiv.symm_apply_apply ((c y.1).val, y.2))
  have hchange := pullbackExtension (i := fun p => (c p).val) (f := fun p => (d p).val)
    (h := (Prod.fst : M × Euclidean r → M))
    (transitionExtension (S.smoothStructure.property.1.2 c hc d hd) hcq hqd)
    continuous_fst.continuousAt
  exact composeExtension hchange hproj

private theorem trivialAtlas_snd_smooth : VectorSmooth (trivialAtlas B)
    (Prod.snd : M × Euclidean r → Euclidean r) := by
  intro q
  refine ⟨continuous_snd.continuousAt, ?_⟩
  rintro _ ⟨c, _, d, (rfl : d = fiberChart r), rfl⟩ _
  refine ⟨univ, isOpen_univ, mem_univ _, fun z => (B.coordinates.linearEquiv.symm z).2,
    B.coordinates.linearEquiv.symm.contDiff.snd.contDiffOn, ?_⟩
  exact Eventually.of_forall fun y =>
    congrArg Prod.snd (B.coordinates.linearEquiv.symm_apply_apply ((c y.1).val, y.2))

/-- Pairing a smooth base map with a smooth vector gives a map to the trivial bundle. -/
private theorem smoothAt_to_trivial {d : ℕ} {k : ModelKind} {X : Type z} [TopologicalSpace X]
    {A : Set (ModelChart d k X)} {h : X → M} {v : X → Euclidean r} {x : X}
    (hh : ManifoldSmoothAt A S.smoothStructure.val h x) (hv : VectorSmoothAt A v x) :
    ManifoldSmoothAt A (trivialAtlas B) (fun y => (h y, v y)) x := by
  refine ⟨hh.1.prodMk hv.1, ?_⟩
  rintro c hc _ ⟨e, he, f, (rfl : f = fiberChart r), rfl⟩ hx hfx
  have hhe : h x ∈ e.source := (productFiberChart_source B.coordinates e ▸ hfx).1
  obtain ⟨U, hU, hxU, G, hG, heG⟩ := hh.2 c hc e he hx hhe
  obtain ⟨T, hT, hxT, F, hF, heF⟩ := hv.2 c hc hx
  refine ⟨U ∩ T, hU.inter hT, ⟨hxU, hxT⟩,
    fun z => B.coordinates.linearEquiv (G z, F z),
    B.coordinates.linearEquiv.contDiff.contDiffOn.comp
      ((hG.mono inter_subset_left).prodMk (hF.mono inter_subset_right)) (mapsTo_univ _ _), ?_⟩
  filter_upwards [heG, heF] with y hy hy'
  rw [productFiberChart_val]
  exact congrArg B.coordinates.linearEquiv (Prod.ext hy hy')

/-- The vector component of any given bundle trivialization is smooth where defined. -/
private theorem trivializationCoordinates_smoothAt (i : ι) (q : TotalSpace (Euclidean r) E)
    (hi : q.proj ∈ B.baseSet i) :
    VectorSmoothAt B.totalManifold.smoothStructure.val
      (fun q : TotalSpace (Euclidean r) E => ((B.trivialization i) q).2) q := by
  let e := B.trivialization i
  have hi' : q.proj ∈ e.baseSet := (B.trivialization_baseSet i).symm ▸ hi
  have hqe : q ∈ e.source := e.mem_source.mpr hi'
  refine ⟨(e.toOpenPartialHomeomorph.continuousAt hqe).snd, ?_⟩
  intro d hd hqd
  obtain ⟨c, hc, hqc⟩ := S.smoothStructure.property.1.1 q.proj
  have hqb : q ∈ (bundleChart B.coordinates e c).source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨hi', hqc⟩
  obtain ⟨W, hW, hqW, F, hF, heF⟩ := transitionExtension
    (B.totalManifold.smoothStructure.property.1.2 d hd _ (B.chart_mem i c hc)) hqd hqb
  refine ⟨W, hW, hqW, fun z => (B.coordinates.linearEquiv.symm (F z)).2,
    B.coordinates.linearEquiv.symm.contDiff.snd.contDiffOn.comp hF (mapsTo_univ _ _), ?_⟩
  filter_upwards [heF, e.open_source.mem_nhds hqe] with y hy hye
  rw [hy]
  change (B.coordinates.linearEquiv.symm ((bundleChart B.coordinates e c) y).val).2 = (e y).2
  rw [bundleChart_val B.coordinates e c y (e.mem_source.mp hye),
    B.coordinates.linearEquiv.symm_apply_apply]

variable (U : Set M) (hU : IsOpen U) (b : LocalFrame B U hU)

private theorem frameLinearEquiv_apply (p : U) (v : Euclidean r) :
    frameLinearEquiv b p v = ∑ j : Fin r, v j • b.section_ j p := by
  simp only [frameLinearEquiv, Basis.equivFun_symm_apply, b.basis_eq]

private theorem frameSynthesis_of_mem (q : M × Euclidean r) (hq : q.1 ∈ U) :
    frameSynthesis b q = ⟨q.1, frameLinearEquiv b ⟨q.1, hq⟩ q.2⟩ := by
  unfold frameSynthesis
  rw [dite_eq_left hq]

private theorem frameAnalysis_of_mem (q : TotalSpace (Euclidean r) E) (hq : q.proj ∈ U) :
    frameAnalysis b q = (q.proj, (frameLinearEquiv b ⟨q.proj, hq⟩).symm q.snd) := by
  unfold frameAnalysis
  rw [dite_eq_left hq]

/-- Coordinates of a section in any original bundle trivialization. -/
private def sectionCoordinates (i : ι) (s : (p : U) → E p.val) (p : U) : Euclidean r :=
  ((B.trivialization i) (⟨p.val, s p⟩ : TotalSpace (Euclidean r) E)).2

private theorem sectionCoordinates_smoothAt (i : ι) (s : (p : U) → E p.val) (p : U)
    (hi : p.val ∈ B.baseSet i)
    (hs : ManifoldSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
      B.totalManifold.smoothStructure.val
      (fun p : U => (⟨p.val, s p⟩ : TotalSpace (Euclidean r) E)) p) :
    VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
      (sectionCoordinates B U i s) p :=
  VectorSmoothAt.comp (g := fun y : U => (⟨y.val, s y⟩ : TotalSpace (Euclidean r) E))
    (x := p) B.totalManifold.smoothStructure.property.1.1
    (trivializationCoordinates_smoothAt B i ⟨p.val, s p⟩ hi) hs

private theorem smoothAt_of_sectionCoordinates (i : ι) (s : (p : U) → E p.val) (p : U)
    (hi : p.val ∈ B.baseSet i)
    (hs : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
      (sectionCoordinates B U i s) p) :
    ManifoldSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
      B.totalManifold.smoothStructure.val
      (fun p : U => (⟨p.val, s p⟩ : TotalSpace (Euclidean r) E)) p :=
  smoothAt_from_trivialization B i hi (subtype_val_smoothAt hU p) hs
    (fun _ => rfl) EventuallyEq.rfl

/-- The columns of the frame in an existing bundle trivialization. -/
private noncomputable def frameMatrix (i : ι) (p : U) : Euclidean r →L[ℝ] Euclidean r :=
  ∑ j : Fin r, (ContinuousLinearMap.proj j).smulRight
    (sectionCoordinates B U i (b.section_ j) p)

private theorem frameMatrix_smoothAt (i : ι) (p : U) (hi : p.val ∈ B.baseSet i) :
    VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU) (frameMatrix B U hU b i) p := by
  apply VectorSmoothAt.sum
  intro j
  exact VectorSmoothAt.postcomp (sectionCoordinates_smoothAt B U hU i (b.section_ j) p hi (b.smooth j p))
    (contDiff_const.smulRight contDiff_id)

private theorem frameMatrix_eq (i : ι) (p : U) (hi : p.val ∈ B.baseSet i) :
    frameMatrix B U hU b i p =
      ((frameLinearEquiv b p).trans (fiberCoordinates B i p.val hi)).toContinuousLinearEquiv := by
  apply ContinuousLinearMap.ext
  intro v
  change (∑ j : Fin r, (ContinuousLinearMap.proj j).smulRight
    (sectionCoordinates B U i (b.section_ j) p)) v =
      fiberCoordinates B i p.val hi (frameLinearEquiv b p v)
  rw [frameLinearEquiv_apply B U hU b]
  simp only [map_sum, map_smul, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    sectionCoordinates, fiberCoordinates_apply]

private theorem frameMatrix_invertible (i : ι) (p : U) (hi : p.val ∈ B.baseSet i) :
    (frameMatrix B U hU b i p).IsInvertible := by
  rw [frameMatrix_eq B U hU b i p hi]
  exact ContinuousLinearMap.isInvertible_equiv

private theorem frameMatrix_coefficients (i : ι) (s : (p : U) → E p.val) (p : U)
    (hi : p.val ∈ B.baseSet i) :
    frameMatrix B U hU b i p (coefficients b s p) = sectionCoordinates B U i s p := by
  rw [frameMatrix_eq B U hU b i p hi]
  change fiberCoordinates B i p.val hi
    ((b.basis p).equivFun.symm ((b.basis p).equivFun (s p))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private theorem inverse_frameMatrix_coordinates (i : ι) (s : (p : U) → E p.val) (p : U)
    (hi : p.val ∈ B.baseSet i) :
    ContinuousLinearMap.inverse (frameMatrix B U hU b i p) (sectionCoordinates B U i s p) =
      coefficients b s p := by
  rw [← frameMatrix_coefficients B U hU b i s p hi, frameMatrix_eq B U hU b i p hi,
    ContinuousLinearMap.inverse_equiv]
  exact ContinuousLinearEquiv.symm_apply_apply _ _

private theorem coefficient_test (s : (p : U) → E p.val) :
    ManifoldSmooth (openSubsetAtlas S.smoothStructure.val U hU)
      B.totalManifold.smoothStructure.val
      (fun p : U => (⟨p.val, s p⟩ : TotalSpace (Euclidean r) E)) ↔
    ∀ j : Fin r, VectorSmooth (openSubsetAtlas S.smoothStructure.val U hU)
      (fun p => coefficients b s p j) := by
  constructor
  · intro hs j p
    obtain ⟨i, hi⟩ := B.covers p.val
    have hm := frameMatrix_smoothAt B U hU b i p hi
    have hc := sectionCoordinates_smoothAt B U hU i s p hi (hs p)
    have hinv := VectorSmoothAt.clm_apply
      (VectorSmoothAt.inverse hm (frameMatrix_invertible B U hU b i p hi)) hc
    have hcoeff : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
        (coefficients b s) p := by
      apply VectorSmoothAt.congr hinv
      have hopen := baseSet_open B i
      filter_upwards [continuousAt_subtype_val.preimage_mem_nhds (hopen.mem_nhds hi)] with y hy
      exact inverse_frameMatrix_coordinates B U hU b i s y hy
    exact VectorSmoothAt.postcomp hcoeff (ContinuousLinearMap.proj j).contDiff
  · intro hc p
    obtain ⟨i, hi⟩ := B.covers p.val
    apply smoothAt_of_sectionCoordinates B U hU i s p hi
    have hm := frameMatrix_smoothAt B U hU b i p hi
    have hv : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
        (coefficients b s) p := VectorSmoothAt.pi (fun j => hc j p)
    apply VectorSmoothAt.congr (VectorSmoothAt.clm_apply hm hv)
    have hopen := baseSet_open B i
    filter_upwards [continuousAt_subtype_val.preimage_mem_nhds (hopen.mem_nhds hi)] with y hy
    exact frameMatrix_coefficients B U hU b i s y hy

private theorem frameAnalysis_smooth :
    ManifoldSmoothOn B.totalManifold.smoothStructure.val (trivialAtlas B)
      (frameAnalysis b) {q | q.proj ∈ U} := by
  intro q hq
  let p : U := ⟨q.proj, hq⟩
  obtain ⟨i, hi⟩ := B.covers q.proj
  have hmat := frameMatrix_smoothAt B U hU b i p hi
  have hinv := VectorSmoothAt.inverse hmat (frameMatrix_invertible B U hU b i p hi)
  have hext := VectorSmoothAt.extendByZero hU hinv
  have hbase := B.projection_smooth q
  have hcomp := VectorSmoothAt.comp (g := TotalSpace.proj) (x := q)
    S.smoothStructure.property.1.1 hext hbase
  have hcoords := trivializationCoordinates_smoothAt B i q hi
  have hv := VectorSmoothAt.clm_apply hcomp hcoords
  have hv' : VectorSmoothAt B.totalManifold.smoothStructure.val
      (fun y => (frameAnalysis b y).2) q := by
    apply VectorSmoothAt.congr hv
    have hiopen := baseSet_open B i
    filter_upwards [hbase.1.preimage_mem_nhds ((hU.inter hiopen).mem_nhds ⟨hq, hi⟩)] with y hy
    rw [frameAnalysis_of_mem B U hU b y hy.1]
    change totalize (fun p : U => ContinuousLinearMap.inverse (frameMatrix B U hU b i p))
      y.proj (((B.trivialization i) y).2) = (frameLinearEquiv b ⟨y.proj, hy.1⟩).symm y.snd
    rw [totalize_of_mem _ _ hy.1, frameMatrix_eq B U hU b i _ hy.2,
      ContinuousLinearMap.inverse_equiv]
    change (frameLinearEquiv b ⟨y.proj, hy.1⟩).symm
      ((fiberCoordinates B i y.proj hy.2).symm (fiberCoordinates B i y.proj hy.2 y.snd)) = _
    rw [LinearEquiv.symm_apply_apply]
  exact smoothAt_to_trivial B hbase hv'

private theorem frameSynthesis_smooth :
    ManifoldSmoothOn (trivialAtlas B) B.totalManifold.smoothStructure.val
      (frameSynthesis b) (U ×ˢ univ) := by
  intro q hq
  let p : U := ⟨q.1, hq.1⟩
  obtain ⟨i, hi⟩ := B.covers q.1
  have hmat := VectorSmoothAt.extendByZero hU (frameMatrix_smoothAt B U hU b i p hi)
  have hbase := trivialAtlas_fst_smooth B q
  have hcomp := VectorSmoothAt.comp (g := Prod.fst) (x := q)
    S.smoothStructure.property.1.1 hmat hbase
  have hv := VectorSmoothAt.clm_apply hcomp (trivialAtlas_snd_smooth B q)
  apply smoothAt_from_trivialization B i hi hbase hv
    (fun _ => rfl)
  have hiopen := baseSet_open B i
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    ((hU.inter hiopen).mem_nhds ⟨hq.1, hi⟩)] with y hy
  rw [frameSynthesis_of_mem B U hU b y hy.1]
  change ((B.trivialization i) ⟨y.1, frameLinearEquiv b ⟨y.1, hy.1⟩ y.2⟩).2 =
    totalize (frameMatrix B U hU b i) y.1 y.2
  rw [totalize_of_mem _ _ hy.1, frameMatrix_eq B U hU b i _ hy.2]
  rfl

/-- A global frame gives exactly its coefficient trivialization. -/
private theorem trivializationOfFrame (b : BundleData.LocalFrame B univ isOpen_univ) :
    ∃ t : SmoothTrivialization B, ∀ p : M,
      t.coordinates p = (frameLinearEquiv b ⟨p, mem_univ p⟩).symm := by
  let coordinates (p : M) : E p ≃ₗ[ℝ] Euclidean r :=
    (frameLinearEquiv b ⟨p, mem_univ p⟩).symm
  have hforward : (fun q : TotalSpace (Euclidean r) E =>
      (q.proj, coordinates q.proj q.snd)) = frameAnalysis b := by
    funext q
    exact (frameAnalysis_of_mem B univ isOpen_univ b q (mem_univ _)).symm
  have hinverse : (fun q : M × Euclidean r =>
      (⟨q.1, (coordinates q.1).symm q.2⟩ : TotalSpace (Euclidean r) E)) = frameSynthesis b := by
    funext q
    exact (frameSynthesis_of_mem B univ isOpen_univ b q (mem_univ _)).symm
  refine ⟨⟨coordinates, ?_, ?_⟩, fun _ => rfl⟩
  · rw [hforward]
    exact fun q => frameAnalysis_smooth B univ isOpen_univ b q (mem_univ _)
  · rw [hinverse]
    exact fun q => frameSynthesis_smooth B univ isOpen_univ b q ⟨mem_univ _, mem_univ _⟩

/-- The inverse images of the standard basis give the actual smooth frame. -/
private theorem frameOfTrivialization (t : SmoothTrivialization B) :
    ∃ b : LocalFrame B univ isOpen_univ,
      ∀ (p : M) (j : Fin r), b.section_ j ⟨p, mem_univ p⟩ =
        (t.coordinates p).symm (Pi.single j 1) := by
  classical
  let b : LocalFrame B univ isOpen_univ := {
    section_ := fun j p => (t.coordinates p.val).symm (Pi.single j 1)
    basis := fun p => (Pi.basisFun ℝ (Fin r)).map (t.coordinates p.val).symm
    basis_eq := by
      intro p j
      simp only [Basis.map_apply, Pi.basisFun_apply]
    smooth := by
      intro j p
      let g : ↥(univ : Set M) → M × Euclidean r := fun q => (q.val, Pi.single j 1)
      have hg : ManifoldSmoothAt (openSubsetAtlas S.smoothStructure.val univ isOpen_univ)
          (trivialAtlas B) g p :=
        smoothAt_to_trivial B (subtype_val_smoothAt isOpen_univ p) (VectorSmoothAt.const _ _ _)
      have hs := t.smooth_inverse (g p)
      refine ⟨hs.1.comp hg.1, ?_⟩
      intro c hc d hd hpc hpd
      obtain ⟨e, he, hpe⟩ := trivialAtlas_covers B (g p)
      have hlast := pullbackExtension (i := fun q => (e q).val)
        (f := fun q => (d (⟨q.1, (t.coordinates q.1).symm q.2⟩ :
          TotalSpace (Euclidean r) E)).val) (h := g) (hs.2 e he d hd hpe hpd) hg.1
      exact composeExtension hlast (hg.2 c hc e he hpc hpe) }
  exact ⟨b, fun _ _ => rfl⟩

private theorem triviality_iff_frame :
    SmoothlyTrivial B ↔ Nonempty (LocalFrame B univ isOpen_univ) := by
  constructor
  · rintro ⟨t⟩
    obtain ⟨b, _⟩ := frameOfTrivialization B t
    exact ⟨b⟩
  · rintro ⟨b⟩
    obtain ⟨t, _⟩ := trivializationOfFrame B b
    exact ⟨t⟩

end Bundle

open Specs.Geo06.SmoothBundleSections

theorem smooth_section_iff_coefficients_conditional : smooth_section_iff_coefficientsType.{u,v,w} :=
  @coefficient_test

theorem smoothlyTrivial_iff_globalFrame_conditional : smoothlyTrivial_iff_globalFrameType.{u,v,w} :=
  @triviality_iff_frame

theorem globalFrame_trivialization_conditional : globalFrame_trivializationType.{u,v,w} :=
  @trivializationOfFrame

theorem trivialization_globalFrame_conditional : trivialization_globalFrameType.{u,v,w} :=
  @frameOfTrivialization

theorem rankZero_conditional : rankZeroType.{u,v,w} := by
  classical
  intro n a M _ S ι E _ _ _ B
  have hzero : ∀ p (v : E p), v = 0 := by
    intro p v
    obtain ⟨i, hi⟩ := B.covers p
    apply (fiberCoordinates B i p hi).injective
    exact Subsingleton.elim _ _
  let b : LocalFrame B univ isOpen_univ := {
    section_ := fun j => Fin.elim0 j
    basis := fun p =>
      (Pi.basisFun ℝ (Fin 0)).map
        (fiberCoordinates B (Classical.choose (B.covers p.val)) p.val
          (Classical.choose_spec (B.covers p.val))).symm
    basis_eq := fun _ j => Fin.elim0 j
    smooth := fun j => Fin.elim0 j }
  refine ⟨hzero, ⟨b⟩, (triviality_iff_frame B).mpr ⟨b⟩, ?_⟩
  exact ⟨fun _ => 0, B.zero_smooth, fun s _ => funext (fun p => hzero p (s p))⟩

end Geo06.SmoothBundleSections

universe v8_closure_0ac12f6ae7881247_u0 v8_closure_0ac12f6ae7881247_u1 v8_closure_0ac12f6ae7881247_u2
theorem _root_.«Geo06».«SmoothBundleSections».«globalFrame_trivialization» : _root_.«Specs».«Geo06».«SmoothBundleSections».«globalFrame_trivializationType».{v8_closure_0ac12f6ae7881247_u0, v8_closure_0ac12f6ae7881247_u1, v8_closure_0ac12f6ae7881247_u2} :=
  @_root_.«Geo06».«SmoothBundleSections».«globalFrame_trivialization_conditional».{v8_closure_0ac12f6ae7881247_u0, v8_closure_0ac12f6ae7881247_u1, v8_closure_0ac12f6ae7881247_u2}
theorem _root_.«Geo06».«SmoothBundleSections».«rankZero» : _root_.«Specs».«Geo06».«SmoothBundleSections».«rankZeroType».{v8_closure_0ac12f6ae7881247_u0, v8_closure_0ac12f6ae7881247_u1, v8_closure_0ac12f6ae7881247_u2} :=
  @_root_.«Geo06».«SmoothBundleSections».«rankZero_conditional».{v8_closure_0ac12f6ae7881247_u0, v8_closure_0ac12f6ae7881247_u1, v8_closure_0ac12f6ae7881247_u2}
theorem _root_.«Geo06».«SmoothBundleSections».«smooth_section_iff_coefficients» : _root_.«Specs».«Geo06».«SmoothBundleSections».«smooth_section_iff_coefficientsType».{v8_closure_0ac12f6ae7881247_u0, v8_closure_0ac12f6ae7881247_u1, v8_closure_0ac12f6ae7881247_u2} :=
  @_root_.«Geo06».«SmoothBundleSections».«smooth_section_iff_coefficients_conditional».{v8_closure_0ac12f6ae7881247_u0, v8_closure_0ac12f6ae7881247_u1, v8_closure_0ac12f6ae7881247_u2}
theorem _root_.«Geo06».«SmoothBundleSections».«smoothlyTrivial_iff_globalFrame» : _root_.«Specs».«Geo06».«SmoothBundleSections».«smoothlyTrivial_iff_globalFrameType».{v8_closure_0ac12f6ae7881247_u0, v8_closure_0ac12f6ae7881247_u1, v8_closure_0ac12f6ae7881247_u2} :=
  @_root_.«Geo06».«SmoothBundleSections».«smoothlyTrivial_iff_globalFrame_conditional».{v8_closure_0ac12f6ae7881247_u0, v8_closure_0ac12f6ae7881247_u1, v8_closure_0ac12f6ae7881247_u2}
theorem _root_.«Geo06».«SmoothBundleSections».«trivialization_globalFrame» : _root_.«Specs».«Geo06».«SmoothBundleSections».«trivialization_globalFrameType».{v8_closure_0ac12f6ae7881247_u0, v8_closure_0ac12f6ae7881247_u1, v8_closure_0ac12f6ae7881247_u2} :=
  @_root_.«Geo06».«SmoothBundleSections».«trivialization_globalFrame_conditional».{v8_closure_0ac12f6ae7881247_u0, v8_closure_0ac12f6ae7881247_u1, v8_closure_0ac12f6ae7881247_u2}
