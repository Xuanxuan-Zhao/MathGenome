import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleOperations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import Mathlib.LinearAlgebra.TensorProduct.Basis

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleGluing
/-! Smooth bundle operations on the prescribed fibers. The coordinate
constructions adapt MathGenome's Ch05.BundleOperations. The local transport
and chart arguments use only the smooth atlas and bundle structure supplied
as data, with gluing supplied separately as a premise. -/
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Geo06.SmoothBundleOperations

open SmoothManifolds (ModelKind productChart_source productChart_val productAtlas_isContDiffAtlas
  transportAtlas_isContDiffAtlas transportAtlas_maps mem_transportedChart_source transportedChart_apply
  manifoldContDiff_comp manifoldContDiff_id manifoldContDiffAt_iff_oneChart
  chartContDiffAt_of_compatible contDiffCompatible_of_germs)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.MapData SmoothManifolds.ProductData SmoothManifolds.BundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData Bundle Set Filter
open scoped Topology

universe u v w z t

open Specs.Geo06.SmoothBundleOperations (exteriorIndex exteriorModelCoordinates)

private abbrev VectorSmoothAt := @SmoothManifolds.FrameData.VectorSmoothAt

namespace VectorSmoothAt
variable {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
  {A : Set (ModelChart n a X)} {V : Type v} {W : Type w} {Z : Type z}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : X → V} {g : X → W} {x : X}

theorem congr (hf : VectorSmoothAt A f x) {g : X → V}
    (h : f =ᶠ[𝓝 x] g) : VectorSmoothAt A g x := by
  refine ⟨hf.1.congr_of_eventuallyEq h.symm, ?_⟩
  intro c hc hx
  obtain ⟨U, hU, hxU, F, hF, he⟩ := hf.2 c hc hx
  exact ⟨U, hU, hxU, F, hF, he.trans h⟩

theorem const (A : Set (ModelChart n a X)) (v : V) (x : X) :
    VectorSmoothAt A (fun _ => v) x :=
  ⟨continuousAt_const, fun _ _ _ =>
    ⟨univ, isOpen_univ, mem_univ _, fun _ => v, contDiffOn_const, Filter.EventuallyEq.rfl⟩⟩

theorem postcompOn (hf : VectorSmoothAt A f x) {h : V → W} {s : Set V}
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

theorem postcomp (hf : VectorSmoothAt A f x) {h : V → W}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) : VectorSmoothAt A (fun y => h (f y)) x :=
  hf.postcompOn isOpen_univ (mem_univ _) hh.contDiffOn

theorem prod (hf : VectorSmoothAt A f x) (hg : VectorSmoothAt A g x) :
    VectorSmoothAt A (fun y => (f y, g y)) x := by
  refine ⟨hf.1.prodMk hg.1, ?_⟩
  intro c hc hx
  obtain ⟨U, hU, hxU, F, hF, heF⟩ := hf.2 c hc hx
  obtain ⟨T, hT, hxT, G, hG, heG⟩ := hg.2 c hc hx
  refine ⟨U ∩ T, hU.inter hT, ⟨hxU, hxT⟩, fun z => (F z, G z),
    (hF.mono inter_subset_left).prodMk (hG.mono inter_subset_right), ?_⟩
  filter_upwards [heF, heG] with y hy hy'
  exact Prod.ext hy hy'

theorem pi {κ : Type*} [Fintype κ] {f : X → κ → V}
    (hf : ∀ j, VectorSmoothAt A (fun y => f y j) x) : VectorSmoothAt A f x := by
  classical
  refine ⟨continuousAt_pi.mpr (fun j => (hf j).1), ?_⟩
  intro c hc hx
  choose U hU hxU F hF he using fun j => (hf j).2 c hc hx
  refine ⟨⋂ j, U j, isOpen_iInter_of_finite hU, mem_iInter.mpr hxU,
    fun z j => F j z, contDiffOn_pi.mpr (fun j => (hF j).mono (iInter_subset _ j)), ?_⟩
  filter_upwards [Filter.eventually_all.mpr he] with y hy
  exact funext hy

theorem clm_apply {f : X → V →L[ℝ] W} {g : X → V}
    (hf : VectorSmoothAt A f x) (hg : VectorSmoothAt A g x) :
    VectorSmoothAt A (fun y => f y (g y)) x :=
  (hf.prod hg).postcomp (contDiff_fst.clm_apply contDiff_snd)

theorem sum {κ : Type*} [Fintype κ] {f : κ → X → V}
    (hf : ∀ j, VectorSmoothAt A (f j) x) :
    VectorSmoothAt A (fun y => ∑ j, f j y) x := by
  exact (pi hf).postcomp (ContDiff.sum (fun j _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => V) j).contDiff))

/-- Vector-valued functions compose with chart-smooth maps. -/
theorem comp {m : ℕ} {b : ModelKind} {Y : Type w} [TopologicalSpace Y]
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

section BundleCharts
variable {n r : ℕ} {a k : ModelKind} {M : Type u} [TopologicalSpace M]
    {E : M → Type v} [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (C : ProductCoordinates n a r .euclidean k)
    (e : Trivialization (Euclidean r) (TotalSpace.proj (F := Euclidean r) (E := E)))
    (c : ModelChart n a M)

@[simp] theorem mem_bundleChart_source (q : TotalSpace (Euclidean r) E) :
    q ∈ (bundleChart C e c).source ↔ q.proj ∈ e.baseSet ∧ q.proj ∈ c.source := by
  change (q ∈ e.source ∧ e q ∈ (productChart C c (fiberChart r)).source) ↔ _
  rw [productChart_source]
  change (q ∈ e.source ∧ ((e q).1 ∈ c.source ∧ (e q).2 ∈ (fiberChart r).source)) ↔ _
  have hf : (fiberChart r).source = univ := rfl
  rw [hf]
  simp only [mem_univ, and_true]
  constructor
  · rintro ⟨hq, hc⟩
    exact ⟨e.mem_source.mp hq, e.coe_fst hq ▸ hc⟩
  · rintro ⟨hq, hc⟩
    exact ⟨e.mem_source.mpr hq, (e.coe_fst' hq).symm ▸ hc⟩

theorem bundleChart_val (q : TotalSpace (Euclidean r) E) (hq : q.proj ∈ e.baseSet) :
    ((bundleChart C e c) q).val = C.linearEquiv ((c q.proj).val, (e q).2) := by
  change C.linearEquiv ((c (e q).1).val, (e q).2) = _
  rw [e.coe_fst' hq]
end BundleCharts

section FiberCoordinates
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] (B : SmoothVectorBundle S r ι E)

/-- The linear coordinate map on a fiber of a specified trivialization. -/
noncomputable def fiberCoordinates (i : ι) (p : M) (hp : p ∈ B.baseSet i) :
    E p ≃ₗ[ℝ] Euclidean r := by
  letI := B.linear i
  exact (B.trivialization i).linearEquivAt ℝ p ((B.trivialization_baseSet i).symm ▸ hp)

@[simp] theorem fiberCoordinates_apply (i : ι) (p : M) (hp : p ∈ B.baseSet i) (v : E p) :
    fiberCoordinates B i p hp v = ((B.trivialization i) ⟨p, v⟩).2 := rfl

@[simp] theorem fiberCoordinates_symm_apply (i : ι) (p : M) (hp : p ∈ B.baseSet i)
    (v : Euclidean r) :
    (fiberCoordinates B i p hp).symm v = (B.trivialization i).symm p v := rfl

end FiberCoordinates

section ParameterCongruence
variable {n d : ℕ} {a b : ModelKind} {M : Type u} {Q : Type v}
  [TopologicalSpace M] [TopologicalSpace Q] {S : SmoothManifold n a M}
  {T : SmoothManifold d b Q} {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f g : M × V → Q} {U : Set M}

/-- Smoothness with vector parameters is local on the stated open base domain. -/
private theorem smoothWithParameters_congr (hU : IsOpen U) (hf : SmoothWithParameters S T f U)
    (heq : ∀ p : M × V, p.1 ∈ U → f p = g p) : SmoothWithParameters S T g U := by
  intro p hp
  have hloc : f =ᶠ[𝓝 p] g := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with q hq
    exact heq q hq
  obtain ⟨hcont, hcharts⟩ := hf p hp
  refine ⟨hcont.congr_of_eventuallyEq hloc.symm, ?_⟩
  intro c hc e he hpc hpe
  obtain ⟨W, hW, hpW, F, hF, hlocF⟩ :=
    hcharts c hc e he hpc (hloc.eq_of_nhds.symm ▸ hpe)
  exact ⟨W, hW, hpW, F, hF, hlocF.trans (hloc.fun_comp (fun q => (e q).val))⟩

end ParameterCongruence

private theorem transported_twice {n : ℕ} {a : ModelKind}
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (e : ModelChart n a X) :
    h.toOpenPartialHomeomorph.trans (h.symm.toOpenPartialHomeomorph.trans e) = e := by
  apply OpenPartialHomeomorph.ext
  · intro x
    change e (h.symm (h x)) = e x
    rw [h.symm_apply_apply]
  · intro x
    change h.symm (h (e.symm x)) = e.symm x
    rw [h.symm_apply_apply]
  · ext x
    change (x ∈ univ ∧ (h x ∈ univ ∧ h.symm (h x) ∈ e.source)) ↔ x ∈ e.source
    simp only [mem_univ, true_and, h.symm_apply_apply]

private theorem transportAtlas_isMaximal {n : ℕ} {a : ModelKind}
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (A : Set (ModelChart n a X)) (hA : IsMaximalContDiffAtlas (⊤ : ℕ∞) A) :
    IsMaximalContDiffAtlas (⊤ : ℕ∞) (transportAtlas h A) := by
  refine ⟨transportAtlas_isContDiffAtlas _ A h hA.1, ?_⟩
  intro D hD hsub
  have hback := transportAtlas_isContDiffAtlas (⊤ : ℕ∞) D h.symm hD
  have hAsub : A ⊆ transportAtlas h.symm D := by
    intro e he
    exact ⟨h.symm.toOpenPartialHomeomorph.trans e, hsub ⟨e, he, rfl⟩,
      transported_twice h e⟩
  have heq := hA.2 _ hback hAsub
  apply Subset.antisymm
  · intro d hd
    have hmem : h.toOpenPartialHomeomorph.trans d ∈ A :=
      heq ▸ (show h.toOpenPartialHomeomorph.trans d ∈ transportAtlas h.symm D from ⟨d, hd, rfl⟩)
    exact ⟨h.toOpenPartialHomeomorph.trans d, hmem, transported_twice h.symm d⟩
  · exact hsub

private noncomputable def transportManifold {n : ℕ} {a : ModelKind}
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold n a X) (h : X ≃ₜ Y) : SmoothManifold n a Y where
  topologicalManifold := {
    hausdorff := by let := S.topologicalManifold.hausdorff; exact h.symm.isEmbedding.t2Space
    secondCountable := by let := S.topologicalManifold.secondCountable; exact h.symm.secondCountableTopology
    atlas := transportAtlas h S.smoothStructure.val
    covers := (transportAtlas_isContDiffAtlas _ _ h S.smoothStructure.property.1).1 }
  smoothStructure := ⟨transportAtlas h S.smoothStructure.val,
    transportAtlas_isMaximal h _ S.smoothStructure.property⟩

private theorem smoothWithParameters_transport {n d : ℕ} {a b : ModelKind}
    {M : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n a M} {T : SmoothManifold d b X}
    {V : Type z} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M × V → X} {U : Set M} (h : X ≃ₜ Y)
    (hf : SmoothWithParameters S T f U) :
    SmoothWithParameters S (transportManifold T h) (fun q => h (f q)) U := by
  intro p hp
  obtain ⟨hcont, hcharts⟩ := hf p hp
  refine ⟨h.continuous.continuousAt.comp hcont, ?_⟩
  rintro c hc _ ⟨d, hd, rfl⟩ hpc hpd
  have hpd' : f p ∈ d.source := by
    simpa only [mem_transportedChart_source, h.symm_apply_apply] using hpd
  obtain ⟨W, hW, hpW, F, hF, heq⟩ := hcharts c hc d hd hpc hpd'
  refine ⟨W, hW, hpW, F, hF, ?_⟩
  simpa only [transportedChart_apply, h.symm_apply_apply] using heq

namespace Transport
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v}
  {E : M → Type w} {F : M → Type z}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E) (e : (p : M) → F p ≃ₗ[ℝ] E p)

noncomputable def totalEquiv : TotalSpace (Euclidean r) F ≃ TotalSpace (Euclidean r) E where
  toFun q := ⟨q.proj, e q.proj q.snd⟩
  invFun q := ⟨q.proj, (e q.proj).symm q.snd⟩
  left_inv q := by cases q; simp
  right_inv q := by cases q; simp

@[implicit_reducible] noncomputable def topology : TopologicalSpace (TotalSpace (Euclidean r) F) :=
  TopologicalSpace.induced (totalEquiv (r := r) e) inferInstance

noncomputable def homeomorph : @Homeomorph (TotalSpace (Euclidean r) F)
    (TotalSpace (Euclidean r) E) (topology (r := r) e) inferInstance := by
  letI := topology (r := r) e
  exact (totalEquiv (r := r) e).toHomeomorphOfIsInducing ⟨rfl⟩

noncomputable def trivialization (i : ι) :
    @Trivialization M (Euclidean r) (TotalSpace (Euclidean r) F) _ _ (topology (r := r) e)
      TotalSpace.proj := by
  letI := topology (r := r) e
  exact (B.trivialization i).compHomeomorph (homeomorph (r := r) e)

section

@[simp] theorem trivialization_apply (i : ι) (q : TotalSpace (Euclidean r) F) :
    letI := topology (r := r) e
    trivialization B e i q = B.trivialization i ⟨q.proj, e q.proj q.snd⟩ := rfl

@[simp] theorem trivialization_baseSet (i : ι) :
    letI := topology (r := r) e
    (trivialization B e i).baseSet = B.baseSet i := B.trivialization_baseSet i

theorem trivialization_linear (i : ι) : letI := topology (r := r) e
    (trivialization B e i).IsLinear ℝ := by
  let := topology (r := r) e
  constructor
  intro p hp
  have hpB : p ∈ B.baseSet i := trivialization_baseSet B e i ▸ hp
  exact ((fiberCoordinates B i p hpB).toLinearMap.comp (e p).toLinearMap).isLinear

theorem trivialization_symm (i : ι) (p : M) (hp : p ∈ B.baseSet i) (v : Euclidean r) :
    letI := topology (r := r) e
    (trivialization B e i).symm p v = (e p).symm ((B.trivialization i).symm p v) := by
  let := topology (r := r) e
  have hpB : p ∈ (B.trivialization i).baseSet := (B.trivialization_baseSet i).symm ▸ hp
  have hpF : p ∈ (trivialization B e i).baseSet := (trivialization_baseSet B e i).symm ▸ hp
  apply (e p).injective
  apply (fiberCoordinates B i p hp).injective
  change ((B.trivialization i) ⟨p, e p ((trivialization B e i).symm p v)⟩).2 =
    ((B.trivialization i) ⟨p, e p ((e p).symm ((B.trivialization i).symm p v))⟩).2
  change ((trivialization B e i) ⟨p, (trivialization B e i).symm p v⟩).2 = _
  rw [Trivialization.apply_mk_symm _ hpF, LinearEquiv.apply_symm_apply,
    Trivialization.apply_mk_symm _ hpB]

noncomputable def manifold : letI := topology (r := r) e
    SmoothManifold (n + r) (productKind n a r .euclidean)
    (TotalSpace (Euclidean r) F) := by
  letI := topology (r := r) e
  exact transportManifold B.totalManifold (homeomorph (r := r) e).symm

theorem manifold_maps : letI := topology (r := r) e
    IsSmoothMap (manifold B e) B.totalManifold (homeomorph (r := r) e) ∧
    IsSmoothMap B.totalManifold (manifold B e) (homeomorph (r := r) e).symm := by
  let := topology (r := r) e
  have hh := transportAtlas_maps (⊤ : ℕ∞) B.totalManifold.smoothStructure.val
    (homeomorph (r := r) e).symm B.totalManifold.smoothStructure.property.1
  exact ⟨hh.2, hh.1⟩

noncomputable def bundle : letI := topology (r := r) e
    SmoothVectorBundle S r ι F := by
  letI := topology (r := r) e
  let H := homeomorph (r := r) e
  have hmaps := manifold_maps B e
  refine {
    baseSet := B.baseSet
    covers := B.covers
    trivialization := trivialization B e
    trivialization_baseSet := trivialization_baseSet B e
    linear := trivialization_linear B e
    coordinates := B.coordinates
    totalManifold := manifold B e
    chart_mem := ?_
    projection_smooth := ?_
    zero_smooth := ?_
    add_smooth := ?_
    smul_smooth := ?_ }
  · intro i c hc
    change bundleChart B.coordinates (trivialization B e i) c ∈
      transportAtlas H.symm B.totalManifold.smoothStructure.val
    refine ⟨bundleChart B.coordinates (B.trivialization i) c, B.chart_mem i c hc, ?_⟩
    change H.toOpenPartialHomeomorph.trans
      ((B.trivialization i).toOpenPartialHomeomorph.trans
        (productChart B.coordinates c (fiberChart r))) =
      (H.transOpenPartialHomeomorph (B.trivialization i).toOpenPartialHomeomorph).trans
        (productChart B.coordinates c (fiberChart r))
    rw [Homeomorph.transOpenPartialHomeomorph_eq_trans, OpenPartialHomeomorph.trans_assoc]
  · exact manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      B.totalManifold.smoothStructure.property.1.1 H TotalSpace.proj
      hmaps.1 B.projection_smooth
  · have hz := manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      B.totalManifold.smoothStructure.property.1.1
      (fun p : M => (⟨p, 0⟩ : TotalSpace (Euclidean r) E)) H.symm
      B.zero_smooth hmaps.2
    have heq : (H.symm ∘ (fun p : M => (⟨p, 0⟩ : TotalSpace (Euclidean r) E))) =
        (fun p : M => (⟨p, 0⟩ : TotalSpace (Euclidean r) F)) := by
      funext p
      change (⟨p, (e p).symm 0⟩ : TotalSpace (Euclidean r) F) = ⟨p, 0⟩
      rw [LinearEquiv.map_zero]
    rw [heq] at hz
    exact hz
  · intro i
    have hh := smoothWithParameters_transport H.symm (B.add_smooth i)
    have hU : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
    apply smoothWithParameters_congr hU hh
    intro q hq
    change (⟨q.1, (e q.1).symm
      ((B.trivialization i).symm q.1 q.2.1 + (B.trivialization i).symm q.1 q.2.2)⟩ :
      TotalSpace (Euclidean r) F) = _
    congr 1
    rw [LinearEquiv.map_add, trivialization_symm B e i q.1 hq,
      trivialization_symm B e i q.1 hq]
  · intro i
    have hh := smoothWithParameters_transport H.symm (B.smul_smooth i)
    have hU : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
    apply smoothWithParameters_congr hU hh
    intro q hq
    change (⟨q.1, (e q.1).symm (q.2.1 • (B.trivialization i).symm q.1 q.2.2)⟩ :
      TotalSpace (Euclidean r) F) = _
    congr 1
    rw [LinearEquiv.map_smul, trivialization_symm B e i q.1 hq]

end
end Transport

/-- The synthesis operator of a finite family of Euclidean vectors. -/
noncomputable def columnOperator {r k : ℕ} (v : Fin k → Euclidean r) :
    Euclidean k →L[ℝ] Euclidean r :=
  ∑ j : Fin k, (ContinuousLinearMap.proj j).smulRight (v j)

@[simp] theorem columnOperator_apply {r k : ℕ} (v : Fin k → Euclidean r)
    (c : Euclidean k) : columnOperator v c = ∑ j, c j • v j := by
  simp [columnOperator]

@[simp] theorem columnOperator_single {r k : ℕ} (v : Fin k → Euclidean r)
    (j : Fin k) : columnOperator v (Pi.single j 1) = v j := by
  classical
  simp [columnOperator_apply, Pi.single_apply, ite_smul]

/-- Smooth columns assemble to a smooth finite matrix, also with zero rows or columns. -/
theorem columnOperator_smooth {d r k : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] {A : Set (ModelChart d a X)}
    {v : X → Fin k → Euclidean r} {p : X}
    (hv : ∀ j, VectorSmoothAt A (fun x => v x j) p) :
    VectorSmoothAt A (fun x => columnOperator (v x)) p := by
  unfold columnOperator
  apply VectorSmoothAt.sum
  intro j
  exact (hv j).postcomp (contDiff_const.smulRight contDiff_id)

section LocalTrivializations
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E)

private theorem isOpen_baseSet (i : ι) : IsOpen (B.baseSet i) :=
  B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet

theorem fiberAtlas_isContDiffAtlas (r : ℕ) :
    IsContDiffAtlas (⊤ : ℕ∞) ({fiberChart r} : Set (ModelChart r .euclidean (Euclidean r))) := by
  constructor
  · intro v
    exact ⟨fiberChart r, mem_singleton _, mem_univ _⟩
  · rintro _ (rfl : _ = fiberChart r) _ (rfl : _ = fiberChart r)
    apply contDiffCompatible_of_germs <;> intro v _ _ <;>
      exact ⟨univ, isOpen_univ, mem_univ _, id, contDiffOn_id, Filter.EventuallyEq.rfl⟩

theorem trivialAtlas_isContDiffAtlas : IsContDiffAtlas (⊤ : ℕ∞) (SmoothManifolds.FrameData.trivialAtlas B) :=
  productAtlas_isContDiffAtlas B.coordinates _ _ _ S.smoothStructure.property.1
    (fiberAtlas_isContDiffAtlas r)

theorem trivialAtlas_fst_smooth : ManifoldSmooth (SmoothManifolds.FrameData.trivialAtlas B)
    S.smoothStructure.val (Prod.fst : M × Euclidean r → M) := by
  intro q
  obtain ⟨c, hc, hqc⟩ := S.smoothStructure.property.1.1 q.1
  apply (manifoldContDiffAt_iff_oneChart _ _ _ (trivialAtlas_isContDiffAtlas B)
    S.smoothStructure.property.1 Prod.fst q).mpr
  refine ⟨continuous_fst.continuousAt,
    productChart B.coordinates c (fiberChart r), ⟨c, hc, fiberChart r, mem_singleton _, rfl⟩,
    c, hc, ?_, hqc, univ, isOpen_univ, mem_univ _,
    fun z => (B.coordinates.linearEquiv.symm z).1,
    B.coordinates.linearEquiv.symm.contDiff.fst.contDiffOn, ?_⟩
  · rw [productChart_source]
    exact ⟨hqc, mem_univ _⟩
  · exact Filter.Eventually.of_forall (fun y => by
      change (B.coordinates.linearEquiv.symm (B.coordinates.linearEquiv ((c y.1).val, y.2))).1 = (c y.1).val
      exact congrArg Prod.fst (B.coordinates.linearEquiv.symm_apply_apply _))

theorem trivialAtlas_snd_smooth : VectorSmooth (SmoothManifolds.FrameData.trivialAtlas B)
    (Prod.snd : M × Euclidean r → Euclidean r) := by
  intro q
  refine ⟨continuous_snd.continuousAt, ?_⟩
  rintro _ ⟨c, hc, d, (rfl : d = fiberChart r), rfl⟩ _
  refine ⟨univ, isOpen_univ, mem_univ _, fun z => (B.coordinates.linearEquiv.symm z).2,
    B.coordinates.linearEquiv.symm.contDiff.snd.contDiffOn, ?_⟩
  exact Filter.Eventually.of_forall (fun y => by
    change (B.coordinates.linearEquiv.symm (B.coordinates.linearEquiv ((c y.1).val, y.2))).2 = y.2
    exact congrArg Prod.snd (B.coordinates.linearEquiv.symm_apply_apply _))

/-- Pairing a smooth base map with a smooth vector gives a map to the trivial bundle. -/
theorem smoothAt_to_trivial {d : ℕ} {k : ModelKind} {X : Type z} [TopologicalSpace X]
    {A : Set (ModelChart d k X)} {h : X → M} {v : X → Euclidean r} {x : X}
    (hh : ManifoldSmoothAt A S.smoothStructure.val h x) (hv : VectorSmoothAt A v x) :
    ManifoldSmoothAt A (SmoothManifolds.FrameData.trivialAtlas B) (fun y => (h y, v y)) x := by
  refine ⟨hh.1.prodMk hv.1, ?_⟩
  rintro c hc _ ⟨e, he, f, (rfl : f = fiberChart r), rfl⟩ hx hfx
  have hhe : h x ∈ e.source := (productChart_source B.coordinates e (fiberChart r) ▸ hfx).1
  obtain ⟨U, hU, hxU, G, hG, heG⟩ := hh.2 c hc e he hx hhe
  obtain ⟨T, hT, hxT, F, hF, heF⟩ := hv.2 c hc hx
  refine ⟨U ∩ T, hU.inter hT, ⟨hxU, hxT⟩,
    fun z => B.coordinates.linearEquiv (G z, F z),
    B.coordinates.linearEquiv.contDiff.contDiffOn.comp
      ((hG.mono inter_subset_left).prodMk (hF.mono inter_subset_right)) (mapsTo_univ _ _), ?_⟩
  filter_upwards [heG, heF] with y hy hy'
  rw [productChart_val]
  exact congrArg B.coordinates.linearEquiv (Prod.ext hy hy')

/-- The vector component of any given bundle trivialization is smooth where defined. -/
theorem trivializationCoordinates_smoothAt (i : ι) (q : TotalSpace (Euclidean r) E)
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
  obtain ⟨W, hW, hqW, F, hF, heF⟩ := chartContDiffAt_of_compatible
    (B.totalManifold.smoothStructure.property.1.2 d hd _ (B.chart_mem i c hc)) hqd hqb
  refine ⟨W, hW, hqW, fun z => (B.coordinates.linearEquiv.symm (F z)).2,
    B.coordinates.linearEquiv.symm.contDiff.snd.contDiffOn.comp hF (mapsTo_univ _ _), ?_⟩
  filter_upwards [heF, e.open_source.mem_nhds hqe] with y hy hye
  rw [hy]
  change (B.coordinates.linearEquiv.symm ((bundleChart B.coordinates e c) y).val).2 = (e y).2
  rw [bundleChart_val B.coordinates e c y (e.mem_source.mp hye),
    B.coordinates.linearEquiv.symm_apply_apply]

/-- A smooth coordinate formula gives a smooth map into E. This lemma does not
assume continuity of that map: continuity is recovered using the trivialization. -/
theorem smoothAt_from_trivialization {d : ℕ} {k : ModelKind} {X : Type z} [TopologicalSpace X]
    {A : Set (ModelChart d k X)} (hA : IsContDiffAtlas (⊤ : ℕ∞) A)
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
    have heq : (h y, v y) = e (f y) := by
      apply Prod.ext
      · exact ((hproj y).symm.trans (e.coe_fst hye).symm)
      · exact hy'.symm
    change f y = e.toOpenPartialHomeomorph.symm (h y, v y)
    rw [heq]
    exact (e.toOpenPartialHomeomorph.left_inv hye).symm
  obtain ⟨c, hc, hxc⟩ := hA.1 x
  obtain ⟨d, hd, hxd⟩ := S.smoothStructure.property.1.1 (h x)
  have hfxd : f x ∈ (bundleChart B.coordinates e d).source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨(hproj x).symm ▸ hi', (hproj x).symm ▸ hxd⟩
  apply (manifoldContDiffAt_iff_oneChart _ _ _ hA
    B.totalManifold.smoothStructure.property.1 f x).mpr
  refine ⟨hcont, c, hc, bundleChart B.coordinates e d, B.chart_mem i d hd, hxc, hfxd, ?_⟩
  obtain ⟨U, hU, hxU, G, hG, heG⟩ := hh.2 c hc d hd hxc hxd
  obtain ⟨T, hT, hxT, F, hF, heF⟩ := hv.2 c hc hxc
  refine ⟨U ∩ T, hU.inter hT, ⟨hxU, hxT⟩,
    fun z => B.coordinates.linearEquiv (G z, F z),
    B.coordinates.linearEquiv.contDiff.contDiffOn.comp
      ((hG.mono inter_subset_left).prodMk (hF.mono inter_subset_right)) (mapsTo_univ _ _), ?_⟩
  filter_upwards [heG, heF, hev, hcoord] with y hy hy' hyi hycoord
  rw [bundleChart_val B.coordinates e d (f y) ((hproj y).symm ▸ hyi), hproj y]
  exact congrArg B.coordinates.linearEquiv (Prod.ext hy (hy'.trans hycoord.symm))

/-- The matrix of an original bundle transition, with harmless values away
from its overlap. -/
noncomputable def bundleTransitionOperator (i j : ι) (p : M) :
    Euclidean r →L[ℝ] Euclidean r :=
  columnOperator (fun l => ((B.trivialization j)
    (⟨p, (B.trivialization i).symm p (Pi.single l 1)⟩ : TotalSpace (Euclidean r) E)).2)

theorem bundleTransitionOperator_apply (i j : ι) (p : M)
    (hi : p ∈ B.baseSet i) (hj : p ∈ B.baseSet j) (v : Euclidean r) :
    bundleTransitionOperator B i j p v = fiberCoordinates B j p hj
      ((fiberCoordinates B i p hi).symm v) := by
  have hh : (bundleTransitionOperator B i j p).toLinearMap =
      ((fiberCoordinates B i p hi).symm.trans (fiberCoordinates B j p hj)).toLinearMap := by
    apply (Pi.basisFun ℝ (Fin r)).ext
    intro l
    rw [Pi.basisFun_apply]
    change columnOperator _ (Pi.single l 1) = _
    rw [columnOperator_single]
    rfl
  exact LinearMap.congr_fun hh v

/-- A column is the fiber coordinate of a smooth local section with constant
coordinates in the source trivialization. -/
private theorem bundleTransitionOperator_smooth (i j : ι) (p : M)
    (hi : p ∈ B.baseSet i) (hj : p ∈ B.baseSet j) :
    VectorSmoothAt S.smoothStructure.val (bundleTransitionOperator B i j) p := by
  unfold bundleTransitionOperator
  apply columnOperator_smooth
  intro l
  let v : Euclidean r := Pi.single l 1
  let s (x : M) : TotalSpace (Euclidean r) E := ⟨x, (B.trivialization i).symm x v⟩
  have hs : ManifoldSmoothAt S.smoothStructure.val B.totalManifold.smoothStructure.val s p := by
    apply smoothAt_from_trivialization B S.smoothStructure.property.1 i hi
      (manifoldContDiff_id _ _ S.smoothStructure.property.1 p)
      (VectorSmoothAt.const _ v p) (fun _ => rfl)
    filter_upwards [(isOpen_baseSet B i).mem_nhds hi] with x hx
    exact congrArg Prod.snd
      (Trivialization.apply_mk_symm _ ((B.trivialization_baseSet i).symm ▸ hx) v)
  exact VectorSmoothAt.comp (g := s) B.totalManifold.smoothStructure.property.1.1
    (trivializationCoordinates_smoothAt B j (s p) hj) hs

end LocalTrivializations

/-- Local linear coordinates on prescribed fibers.
The transition operators are totalized only to avoid imposing data off overlaps. -/
structure CoordinatePresentation {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n a M) (r : ℕ) (ι : Type v)
    (E : M → Type w) [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] where
  domain : ι → Set M
  isOpen_domain : ∀ i, IsOpen (domain i)
  covers : ∀ p, ∃ i, p ∈ domain i
  coord : ∀ i p, p ∈ domain i → E p ≃ₗ[ℝ] Euclidean r
  transition : ι → ι → M → (Euclidean r →L[ℝ] Euclidean r)
  transition_eq : ∀ i j p (hi : p ∈ domain i) (hj : p ∈ domain j) v,
    transition i j p v = coord j p hj ((coord i p hi).symm v)
  smooth : ∀ i j p, p ∈ domain i → p ∈ domain j →
    VectorSmoothAt S.smoothStructure.val (transition i j) p

namespace CoordinatePresentation
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  (C : CoordinatePresentation S r ι E)

noncomputable def cocycle : OverlapCocycle S r ι where
  baseSet := C.domain
  isOpen_baseSet := C.isOpen_domain
  covers := C.covers
  g i j p := ((C.coord i p.val p.property.1).symm.trans
    (C.coord j p.val p.property.2)).toContinuousLinearEquiv
  self i p hp := by
    apply ContinuousLinearEquiv.ext
    funext v
    exact (C.coord i p hp).apply_symm_apply v
  comp i j k p hi hj hk := by
    apply ContinuousLinearMap.ext
    intro v
    change C.coord k p hk ((C.coord j p hj).symm
      (C.coord j p hj ((C.coord i p hi).symm v))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  smooth i j p := by
    have heq : (fun q : ↥(C.domain i ∩ C.domain j) =>
        ((((C.coord i q.val q.property.1).symm.trans
          (C.coord j q.val q.property.2)).toContinuousLinearEquiv :
            Euclidean r →L[ℝ] Euclidean r))) = fun q => C.transition i j q.val := by
      funext q
      apply ContinuousLinearMap.ext
      intro v
      exact (C.transition_eq i j q.val q.property.1 q.property.2 v).symm
    rw [heq]
    have hs := C.smooth i j p.val p.property.1 p.property.2
    refine ⟨hs.1.comp continuousAt_subtype_val, ?_⟩
    intro c hc hp
    obtain ⟨W, hW, hpW, F, hF, he⟩ := hs.2 c hc hp
    exact ⟨W, hW, hpW, F, hF, he.comp_tendsto continuousAt_subtype_val⟩

/-- Glue the given overlaps, then transport the smooth structure along the
fiberwise equivalences determined by the input coordinates. -/
theorem exists_bundle
    (glue : Specs.Geo06.SmoothBundleGluing.exists_gluedBundle_fromOverlapType.{u,v}) :
    ∃ V : BundleSpace S r ι E, letI := V.topology; (∀ i, V.bundle.baseSet i = C.domain i) ∧
      ∀ i p (hp : p ∈ C.domain i) v,
        ((V.bundle.trivialization i) ⟨p, v⟩).2 = C.coord i p hp v := by
  classical
  obtain ⟨D, hD, htransition, ⟨G⟩⟩ := glue C.cocycle
  let := G.addCommGroup
  let := G.module
  let := G.topology
  have hbase i : G.bundle.baseSet i = C.domain i := (G.realizes.1 i).trans (hD i)
  let k (p : M) : ι := Classical.choose (C.covers p)
  have hk (p : M) : p ∈ C.domain (k p) := Classical.choose_spec (C.covers p)
  let e (p : M) : E p ≃ₗ[ℝ] G.Fiber p :=
    (C.coord (k p) p (hk p)).trans
      (fiberCoordinates G.bundle (k p) p ((hbase (k p)).symm ▸ hk p)).symm
  let V : BundleSpace S r ι E := {
    topology := Transport.topology (r := r) e
    bundle := Transport.bundle G.bundle e }
  refine ⟨V, hbase, ?_⟩
  intro i p hp v
  change ((G.bundle.trivialization i) ⟨p, e p v⟩).2 = _
  have hiD : p ∈ D.baseSet (k p) := (hD (k p)).symm ▸ hk p
  have hjD : p ∈ D.baseSet i := (hD i).symm ▸ hp
  have h := G.realizes.2 (k p) i p hiD hjD (C.coord (k p) p (hk p) v)
  change ((G.bundle.trivialization i) ⟨p, e p v⟩).2 = _ at h
  rw [h, htransition (k p) i p (hk p) hp]
  change C.coord i p hp ((C.coord (k p) p (hk p)).symm
    (C.coord (k p) p (hk p) v)) = _
  rw [LinearEquiv.symm_apply_apply]

end CoordinatePresentation

/-- Every smooth bundle gives a smooth coordinate presentation on its original cover. -/
noncomputable def bundlePresentation {n r : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) : CoordinatePresentation S r ι E where
  domain := B.baseSet
  isOpen_domain i := B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  covers := B.covers
  coord := fiberCoordinates B
  transition := bundleTransitionOperator B
  transition_eq := bundleTransitionOperator_apply B
  smooth := bundleTransitionOperator_smooth B

/-- Coordinate presentations pull back by smooth maps, including at the boundary. -/
noncomputable def CoordinatePresentation.pullback {n m r : ℕ} {a b : ModelKind}
    {M : Type u} {P : Type z} [TopologicalSpace M] [TopologicalSpace P]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    (C : CoordinatePresentation S r ι E) (T : SmoothManifold m b P)
    (f : P → M) (hf : IsSmoothMap T S f) :
    CoordinatePresentation T r ι (fun p => E (f p)) where
  domain i := f ⁻¹' C.domain i
  isOpen_domain i := (C.isOpen_domain i).preimage (continuous_iff_continuousAt.mpr (fun p => (hf p).1))
  covers p := C.covers (f p)
  coord i p hp := C.coord i (f p) hp
  transition i j p := C.transition i j (f p)
  transition_eq i j p hi hj v := C.transition_eq i j (f p) hi hj v
  smooth i j p hi hj := (C.smooth i j (f p) hi hj).comp S.smoothStructure.property.1.1 (hf p)

theorem exists_pullback_conditional.{base, source, fiber, index}
    (glue : Specs.Geo06.SmoothBundleGluing.exists_gluedBundle_fromOverlapType.{source,index}) :
    Specs.Geo06.SmoothBundleOperations.exists_pullbackType.{base,source,fiber,index} := by
  intro n m r a b M P _ _ S ι E _ _ _ B T f hf
  let C := (bundlePresentation B).pullback T f hf
  obtain ⟨V, hbase, hcoord⟩ := C.exists_bundle glue
  let := V.topology
  refine ⟨{ space := V, baseSet := hbase, coordinates := hcoord, canonical_smooth := ?_ }⟩
  intro q
  obtain ⟨i, hi⟩ := V.bundle.covers q.proj
  have hiB : f q.proj ∈ B.baseSet i := by
    change q.proj ∈ C.domain i
    rw [← hbase i]
    exact hi
  have hproj := manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ T.smoothStructure.property.1.1
    (TotalSpace.proj : Bundle.TotalSpace (Euclidean r) (fun p => E (f p)) → P) f
    V.bundle.projection_smooth hf
  apply smoothAt_from_trivialization B V.bundle.totalManifold.smoothStructure.property.1
    i hiB (hproj q) (trivializationCoordinates_smoothAt V.bundle i q hi) (fun _ => rfl)
  have hev := (V.bundle.projection_smooth q).1.preimage_mem_nhds
    ((C.isOpen_domain i).mem_nhds hiB)
  filter_upwards [hev] with y hy
  exact (hcoord i y.proj hy y.snd).symm

noncomputable def dualCoordinates {r : ℕ} {V : Type w}
    [AddCommGroup V] [Module ℝ V] (e : V ≃ₗ[ℝ] Euclidean r) :
    Module.Dual ℝ V ≃ₗ[ℝ] Euclidean r :=
  e.symm.dualMap.trans (Pi.basisFun ℝ (Fin r)).dualBasis.equivFun

@[simp] theorem dualCoordinates_apply {r : ℕ} {V : Type w}
    [AddCommGroup V] [Module ℝ V] (e : V ≃ₗ[ℝ] Euclidean r)
    (lam : Module.Dual ℝ V) (j : Fin r) :
    dualCoordinates e lam j = lam (e.symm (Pi.single j 1)) := by
  simp [dualCoordinates, Module.Basis.dualBasis_equivFun]

theorem dualCoordinates_symm_apply {r : ℕ} {V : Type w}
    [AddCommGroup V] [Module ℝ V] (e : V ≃ₗ[ℝ] Euclidean r)
    (v : Euclidean r) (x : V) :
    (dualCoordinates e).symm v x = ∑ j, v j * e x j := by
  have he := (Pi.basisFun ℝ (Fin r)).sum_equivFun (e x)
  have hex : x = ∑ j, e x j • e.symm (Pi.single j 1) := by
    simpa using (congrArg e.symm he).symm
  conv_lhs => rw [hex, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  have hv := congrFun ((dualCoordinates e).apply_symm_apply v) j
  rw [dualCoordinates_apply] at hv
  rw [hv]
  exact mul_comm (e x j) (v j)

noncomputable def CoordinatePresentation.dual {n r : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    {ι : Type v} {E : M → Type w} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    (C : CoordinatePresentation S r ι E) :
    CoordinatePresentation S r ι (fun p => Module.Dual ℝ (E p)) where
  domain := C.domain
  isOpen_domain := C.isOpen_domain
  covers := C.covers
  coord i p hp := dualCoordinates (C.coord i p hp)
  transition i j p := columnOperator
    (fun l k => C.transition j i p (Pi.single k 1) l)
  transition_eq i j p hi hj v := by
    funext k
    rw [dualCoordinates_apply, dualCoordinates_symm_apply, columnOperator_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [C.transition_eq j i p hj hi]
  smooth i j p hi hj := by
    apply columnOperator_smooth
    intro l
    apply VectorSmoothAt.pi
    intro k
    exact ((C.smooth j i p hj hi).clm_apply
      (VectorSmoothAt.const _ (Pi.single k 1) p)).postcomp
      (ContinuousLinearMap.proj l).contDiff

theorem exists_dual_conditional
    (glue : Specs.Geo06.SmoothBundleGluing.exists_gluedBundle_fromOverlapType.{u,v}) : Specs.Geo06.SmoothBundleOperations.exists_dualType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B
  obtain ⟨V, hbase, hcoord⟩ := (bundlePresentation B).dual.exists_bundle glue
  let := V.topology
  refine ⟨{ space := V, baseSet := hbase, coordinates := ?_ }⟩
  intro i p hp lam j
  rw [hcoord i p hp lam]
  exact dualCoordinates_apply (fiberCoordinates B i p hp) lam j

/-- Concatenate the two standard coordinate blocks. -/
noncomputable def sumCoordinates (r s : ℕ) :
    (Euclidean r × Euclidean s) ≃ₗ[ℝ] Euclidean (r+s) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin s) ℝ ℝ).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)

@[simp] theorem sumCoordinates_left {r s : ℕ} (v : Euclidean r × Euclidean s) (j : Fin r) :
    sumCoordinates r s v (Fin.castAdd s j) = v.1 j := by
  simp [sumCoordinates, LinearEquiv.sumArrowLequivProdArrow]
  rfl

@[simp] theorem sumCoordinates_right {r s : ℕ} (v : Euclidean r × Euclidean s) (j : Fin s) :
    sumCoordinates r s v (Fin.natAdd r j) = v.2 j := by
  simp [sumCoordinates, LinearEquiv.sumArrowLequivProdArrow]
  rfl

noncomputable def CoordinatePresentation.directSum {n r s : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    {ι : Type v} {κ : Type t} {E : M → Type w} {F : M → Type z}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    (C : CoordinatePresentation S r ι E) (D : CoordinatePresentation S s κ F) :
    CoordinatePresentation S (r+s) (ι × κ) (fun p => E p × F p) where
  domain i := C.domain i.1 ∩ D.domain i.2
  isOpen_domain i := (C.isOpen_domain i.1).inter (D.isOpen_domain i.2)
  covers p := by obtain ⟨i, hi⟩ := C.covers p; obtain ⟨j, hj⟩ := D.covers p; exact ⟨(i,j), hi,hj⟩
  coord i p hp := ((C.coord i.1 p hp.1).prodCongr (D.coord i.2 p hp.2)).trans (sumCoordinates r s)
  transition i j p := columnOperator (fun l => sumCoordinates r s
    (C.transition i.1 j.1 p ((sumCoordinates r s).symm (Pi.single l 1)).1,
      D.transition i.2 j.2 p ((sumCoordinates r s).symm (Pi.single l 1)).2))
  transition_eq i j p hi hj v := by
    change p ∈ C.domain i.1 ∧ p ∈ D.domain i.2 at hi
    change p ∈ C.domain j.1 ∧ p ∈ D.domain j.2 at hj
    have heq : (columnOperator (fun l => sumCoordinates r s
        (C.transition i.1 j.1 p ((sumCoordinates r s).symm (Pi.single l 1)).1,
          D.transition i.2 j.2 p ((sumCoordinates r s).symm (Pi.single l 1)).2))).toLinearMap =
        ((((C.coord i.1 p hi.1).prodCongr (D.coord i.2 p hi.2)).trans (sumCoordinates r s)).symm.trans
          (((C.coord j.1 p hj.1).prodCongr (D.coord j.2 p hj.2)).trans (sumCoordinates r s))).toLinearMap := by
      apply (Pi.basisFun ℝ (Fin (r+s))).ext
      intro l
      rw [Pi.basisFun_apply]
      change (columnOperator _) (Pi.single l 1) = _
      rw [columnOperator_single,
        C.transition_eq i.1 j.1 p hi.1 hj.1, D.transition_eq i.2 j.2 p hi.2 hj.2]
      rfl
    exact LinearMap.congr_fun heq v
  smooth i j p hi hj := by
    apply columnOperator_smooth
    intro l
    exact (((C.smooth i.1 j.1 p hi.1 hj.1).clm_apply (VectorSmoothAt.const _ _ p)).prod
      ((D.smooth i.2 j.2 p hi.2 hj.2).clm_apply (VectorSmoothAt.const _ _ p))).postcomp
      (sumCoordinates r s).toContinuousLinearEquiv.contDiff

theorem exists_directSum_conditional.{base, leftIndex, leftFiber, rightFiber, rightIndex}
    (glue : Specs.Geo06.SmoothBundleGluing.exists_gluedBundle_fromOverlapType.{base,max leftIndex rightIndex}) :
    Specs.Geo06.SmoothBundleOperations.exists_directSumType.{base,leftIndex,leftFiber,rightFiber,rightIndex} := by
  intro n r s a M _ S ι κ E F _ _ _ _ _ _ B D
  obtain ⟨V, hbase, hcoord⟩ := ((bundlePresentation B).directSum (bundlePresentation D)).exists_bundle glue
  let := V.topology
  refine ⟨{ space := V, baseSet := hbase, coordinates_left := ?_, coordinates_right := ?_ }⟩
  · intro i p hp v j
    rw [hcoord i p ((hbase i) ▸ hp) v]
    exact sumCoordinates_left _ j
  · intro i p hp v j
    rw [hcoord i p ((hbase i) ▸ hp) v]
    exact sumCoordinates_right _ j

/-- Standard ordered tensor coordinates. -/
noncomputable def tensorModelCoordinates (r s : ℕ) :
    TensorProduct ℝ (Euclidean r) (Euclidean s) ≃ₗ[ℝ] Euclidean (r*s) :=
  (((Pi.basisFun ℝ (Fin r)).tensorProduct (Pi.basisFun ℝ (Fin s))).reindex
    finProdFinEquiv).equivFun

@[simp] theorem tensorModelCoordinates_tmul {r s : ℕ} (v : Euclidean r) (w : Euclidean s)
    (j : Fin r) (k : Fin s) :
    tensorModelCoordinates r s (TensorProduct.tmul ℝ v w) (finProdFinEquiv (j,k)) = v j * w k := by
  simp [tensorModelCoordinates, Module.Basis.equivFun_apply, mul_comm]

@[simp] theorem tensorModelCoordinates_symm_single {r s : ℕ} (l : Fin (r*s)) :
    (tensorModelCoordinates r s).symm (Pi.single l 1) =
      TensorProduct.tmul ℝ (Pi.single (finProdFinEquiv.symm l).1 1)
        (Pi.single (finProdFinEquiv.symm l).2 1) := by
  classical
  change ((((Pi.basisFun ℝ (Fin r)).tensorProduct (Pi.basisFun ℝ (Fin s))).reindex
    finProdFinEquiv).equivFun.symm (Pi.single l 1)) = _
  rw [Module.Basis.equivFun_symm_apply]
  simp [Pi.single_apply, ite_smul, Module.Basis.reindex_apply,
    Module.Basis.tensorProduct_apply']

noncomputable def tensorCoordinates {r s : ℕ} {V : Type w} {W : Type z}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] Euclidean r) (f : W ≃ₗ[ℝ] Euclidean s) :
    TensorProduct ℝ V W ≃ₗ[ℝ] Euclidean (r*s) :=
  (TensorProduct.congr e f).trans (tensorModelCoordinates r s)

@[simp] theorem tensorCoordinates_tmul {r s : ℕ} {V : Type w} {W : Type z}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] Euclidean r) (f : W ≃ₗ[ℝ] Euclidean s) (v : V) (w : W)
    (j : Fin r) (k : Fin s) :
    tensorCoordinates e f (TensorProduct.tmul ℝ v w) (finProdFinEquiv (j,k)) = e v j * f w k := by
  simp [tensorCoordinates]

@[simp] theorem tensorCoordinates_symm_single {r s : ℕ} {V : Type w} {W : Type z}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] Euclidean r) (f : W ≃ₗ[ℝ] Euclidean s) (l : Fin (r*s)) :
    (tensorCoordinates e f).symm (Pi.single l 1) =
      TensorProduct.tmul ℝ (e.symm (Pi.single (finProdFinEquiv.symm l).1 1))
        (f.symm (Pi.single (finProdFinEquiv.symm l).2 1)) := by
  simp [tensorCoordinates, TensorProduct.congr_symm]

noncomputable def CoordinatePresentation.tensor {n r s : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    {ι : Type v} {κ : Type t} {E : M → Type w} {F : M → Type z}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    (C : CoordinatePresentation S r ι E) (D : CoordinatePresentation S s κ F) :
    CoordinatePresentation S (r*s) (ι × κ) (fun p => TensorProduct ℝ (E p) (F p)) where
  domain i := C.domain i.1 ∩ D.domain i.2
  isOpen_domain i := (C.isOpen_domain i.1).inter (D.isOpen_domain i.2)
  covers p := by obtain ⟨i, hi⟩ := C.covers p; obtain ⟨j, hj⟩ := D.covers p; exact ⟨(i,j), hi,hj⟩
  coord i p hp := tensorCoordinates (C.coord i.1 p hp.1) (D.coord i.2 p hp.2)
  transition i j p := columnOperator (fun l k =>
    C.transition i.1 j.1 p (Pi.single (finProdFinEquiv.symm l).1 1) (finProdFinEquiv.symm k).1 *
      D.transition i.2 j.2 p (Pi.single (finProdFinEquiv.symm l).2 1) (finProdFinEquiv.symm k).2)
  transition_eq i j p hi hj v := by
    change p ∈ C.domain i.1 ∧ p ∈ D.domain i.2 at hi
    change p ∈ C.domain j.1 ∧ p ∈ D.domain j.2 at hj
    have heq : (columnOperator (fun l k =>
        C.transition i.1 j.1 p (Pi.single (finProdFinEquiv.symm l).1 1) (finProdFinEquiv.symm k).1 *
          D.transition i.2 j.2 p (Pi.single (finProdFinEquiv.symm l).2 1) (finProdFinEquiv.symm k).2)).toLinearMap =
        ((tensorCoordinates (C.coord i.1 p hi.1) (D.coord i.2 p hi.2)).symm.trans
          (tensorCoordinates (C.coord j.1 p hj.1) (D.coord j.2 p hj.2))).toLinearMap := by
      apply (Pi.basisFun ℝ (Fin (r*s))).ext
      intro l
      rw [Pi.basisFun_apply]
      change (columnOperator _) (Pi.single l 1) = _
      rw [columnOperator_single]
      funext k
      change _ = tensorCoordinates (C.coord j.1 p hj.1) (D.coord j.2 p hj.2)
        ((tensorCoordinates (C.coord i.1 p hi.1) (D.coord i.2 p hi.2)).symm (Pi.single l 1)) k
      conv_rhs => rw [← finProdFinEquiv.apply_symm_apply k]
      simp only [tensorCoordinates_symm_single]
      rw [C.transition_eq i.1 j.1 p hi.1 hj.1, D.transition_eq i.2 j.2 p hi.2 hj.2]
      exact (tensorCoordinates_tmul _ _ _ _
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).symm
    exact LinearMap.congr_fun heq v
  smooth i j p hi hj := by
    apply columnOperator_smooth
    intro l
    apply VectorSmoothAt.pi
    intro k
    exact ((((C.smooth i.1 j.1 p hi.1 hj.1).clm_apply
      (VectorSmoothAt.const _ _ p)).postcomp (ContinuousLinearMap.proj _).contDiff).prod
      (((D.smooth i.2 j.2 p hi.2 hj.2).clm_apply
      (VectorSmoothAt.const _ _ p)).postcomp (ContinuousLinearMap.proj _).contDiff)).postcomp
      (contDiff_fst.mul contDiff_snd)

theorem exists_tensor_conditional.{base, leftIndex, leftFiber, rightFiber, rightIndex}
    (glue : Specs.Geo06.SmoothBundleGluing.exists_gluedBundle_fromOverlapType.{base,max leftIndex rightIndex}) :
    Specs.Geo06.SmoothBundleOperations.exists_tensorType.{base,leftIndex,leftFiber,rightFiber,rightIndex} := by
  intro n r s a M _ S ι κ E F _ _ _ _ _ _ B D
  obtain ⟨V, hbase, hcoord⟩ := ((bundlePresentation B).tensor (bundlePresentation D)).exists_bundle glue
  let := V.topology
  refine ⟨{ space := V, baseSet := hbase, coordinates := ?_ }⟩
  intro i p hp v w j k
  rw [hcoord i p ((hbase i) ▸ hp)]
  exact tensorCoordinates_tmul _ _ v w j k

/-- Functorial linear equivalence on the actual homogeneous exterior powers. -/
noncomputable def exteriorEquiv {V : Type w} {W : Type z}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (k : ℕ) (e : V ≃ₗ[ℝ] W) : (⋀[ℝ]^k V) ≃ₗ[ℝ] (⋀[ℝ]^k W) :=
  LinearEquiv.ofLinearMap (exteriorPower.map k e.toLinearMap)
    (exteriorPower.map k e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp)
    (by rw [← exteriorPower.map_comp]; simp)

@[simp] theorem exteriorEquiv_apply_ιMulti {V : Type w} {W : Type z}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (k : ℕ) (e : V ≃ₗ[ℝ] W) (v : Fin k → V) :
    exteriorEquiv k e (exteriorPower.ιMulti ℝ k v) = exteriorPower.ιMulti ℝ k (fun j => e (v j)) :=
  exteriorPower.map_apply_ιMulti e.toLinearMap v

private theorem exterior_coordinates_wedge {r k : ℕ} (v : Fin k → Euclidean r)
    (s : Set.powersetCard (Fin r) k) :
    exteriorModelCoordinates r k (exteriorPower.ιMulti ℝ k v) (exteriorIndex r k s) =
      (Matrix.of fun i j => v i (Set.powersetCard.ofFinEmbEquiv.symm s j)).det := by
  rw [exteriorModelCoordinates, Module.Basis.equivFun_apply,
    Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  simp only [Module.Basis.coord_apply, Pi.basisFun_repr]

private theorem exterior_coordinates_symm_single {r k : ℕ}
    (s : Set.powersetCard (Fin r) k) :
    (exteriorModelCoordinates r k).symm (Pi.single (exteriorIndex r k s) 1) =
      exteriorPower.ιMulti ℝ k
        (fun j => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s j) 1) := by
  change ((((Pi.basisFun ℝ (Fin r)).exteriorPower k).reindex
    (exteriorIndex r k)).equivFun).symm _ = _
  rw [Module.Basis.equivFun_symm_apply]
  simp [Pi.single_apply, ite_smul, Module.Basis.reindex_apply,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, Pi.basisFun_apply, Function.comp_def]

/-- The induced exterior-power operator in the chosen increasing wedge basis. -/
private noncomputable def exteriorOperator {r k : ℕ} (A : Euclidean r →L[ℝ] Euclidean r) :
    Euclidean (r.choose k) →L[ℝ] Euclidean (r.choose k) :=
  let L := exteriorModelCoordinates r k
  LinearMap.toContinuousLinearMap
    (L.toLinearMap.comp ((exteriorPower.map k A.toLinearMap).comp L.symm.toLinearMap))

/-- The row indexed by s and the column indexed by t give the corresponding
minor of the original matrix. -/
private theorem exteriorOperator_entry {r k : ℕ} (A : Euclidean r →L[ℝ] Euclidean r)
    (s t : Set.powersetCard (Fin r) k) :
    exteriorOperator A (Pi.single (exteriorIndex r k t) 1) (exteriorIndex r k s) =
      (Matrix.of fun i j =>
        A (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm t j) 1)
          (Set.powersetCard.ofFinEmbEquiv.symm s i)).det := by
  change exteriorModelCoordinates r k (exteriorPower.map k A.toLinearMap
    ((exteriorModelCoordinates r k).symm (Pi.single (exteriorIndex r k t) 1)))
      (exteriorIndex r k s) = _
  rw [exterior_coordinates_symm_single, exteriorPower.map_apply_ιMulti, exterior_coordinates_wedge]
  exact Matrix.det_transpose _

private theorem exteriorOperator_smooth {d r k : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] {A : Set (ModelChart d a X)}
    {T : X → (Euclidean r →L[ℝ] Euclidean r)} {p : X}
    (hT : VectorSmoothAt A T p) :
    VectorSmoothAt A (fun x => exteriorOperator (k := k) (T x)) p := by
  classical
  have hcol (l : Fin (r.choose k)) : VectorSmoothAt A
      (fun x => exteriorOperator (T x) (Pi.single l 1)) p := by
    obtain ⟨t, rfl⟩ := (exteriorIndex r k).surjective l
    apply VectorSmoothAt.pi
    intro j
    obtain ⟨s, rfl⟩ := (exteriorIndex r k).surjective j
    have hentries : VectorSmoothAt A (fun x (i j : Fin k) =>
        T x (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm t j) 1)
          (Set.powersetCard.ofFinEmbEquiv.symm s i)) p := by
      apply VectorSmoothAt.pi
      intro i
      apply VectorSmoothAt.pi
      intro j
      exact (hT.clm_apply (VectorSmoothAt.const _ _ p)).postcomp
        (ContinuousLinearMap.proj _).contDiff
    apply (hentries.postcomp (h := fun w : Fin k → Fin k → ℝ => (Matrix.of w).det) ?_).congr
    · exact Eventually.of_forall (fun x => (exteriorOperator_entry (T x) s t).symm)
    · simp only [Matrix.det_apply, Matrix.of_apply]
      fun_prop
  have heq (x : X) : exteriorOperator (k := k) (T x) =
      columnOperator (fun l => exteriorOperator (T x) (Pi.single l 1)) := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := (Pi.basisFun ℝ (Fin (r.choose k))).sum_equivFun v
    conv_lhs => rw [← hv]
    rw [columnOperator_apply]
    simp only [map_sum, map_smul, Pi.basisFun_apply, Pi.basisFun_equivFun, LinearEquiv.refl_apply]
  exact (columnOperator_smooth hcol).congr (Eventually.of_forall fun x => (heq x).symm)

noncomputable def CoordinatePresentation.exterior {n r : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    {ι : Type v} {E : M → Type w} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    (C : CoordinatePresentation S r ι E) (k : ℕ) :
    CoordinatePresentation S (r.choose k) ι (fun p => ⋀[ℝ]^k (E p)) where
  domain := C.domain
  isOpen_domain := C.isOpen_domain
  covers := C.covers
  coord i p hp := (exteriorEquiv k (C.coord i p hp)).trans (exteriorModelCoordinates r k)
  transition i j p := exteriorOperator (k := k) (C.transition i j p)
  transition_eq i j p hi hj v := by
    have hT : (C.transition i j p).toLinearMap =
        ((C.coord i p hi).symm.trans (C.coord j p hj)).toLinearMap := by
      apply LinearMap.ext
      intro x
      exact C.transition_eq i j p hi hj x
    change exteriorModelCoordinates r k (exteriorPower.map k (C.transition i j p).toLinearMap
      ((exteriorModelCoordinates r k).symm v)) = _
    rw [hT]
    change _ = exteriorModelCoordinates r k (exteriorPower.map k (C.coord j p hj).toLinearMap
      (exteriorPower.map k (C.coord i p hi).symm.toLinearMap
        ((exteriorModelCoordinates r k).symm v)))
    rw [show ((C.coord i p hi).symm.trans (C.coord j p hj)).toLinearMap =
      (C.coord j p hj).toLinearMap.comp (C.coord i p hi).symm.toLinearMap from rfl,
      exteriorPower.map_comp]
    rfl
  smooth i j p hi hj := exteriorOperator_smooth (C.smooth i j p hi hj)

theorem exists_exterior_conditional
    (glue : Specs.Geo06.SmoothBundleGluing.exists_gluedBundle_fromOverlapType.{u,v}) : Specs.Geo06.SmoothBundleOperations.exists_exteriorType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B k
  obtain ⟨V, hbase, hcoord⟩ := ((bundlePresentation B).exterior k).exists_bundle glue
  let := V.topology
  refine ⟨{ space := V
            modelEquiv := exteriorModelCoordinates r k
            baseSet := hbase
            coordinates := ?_ }, rfl⟩
  intro i p hp v
  rw [hcoord i p hp]
  exact congrArg (exteriorModelCoordinates r k)
    (exteriorEquiv_apply_ιMulti k (fiberCoordinates B i p hp) v)

/-- A map over the base is smooth when its local coordinate expression is
the identity on each fiber. -/
private theorem smooth_of_matching_coordinates {n r : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} {ι : Type v}
    {E : M → Type w} {F : M → Type z}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] [TopologicalSpace (TotalSpace (Euclidean r) F)]
    (B : SmoothVectorBundle S r ι E) (D : SmoothVectorBundle S r ι F)
    (e : (p : M) → E p → F p)
    (hbase : ∀ i, B.baseSet i = D.baseSet i)
    (hcoord : ∀ i p, p ∈ B.baseSet i → ∀ v : E p,
      ((D.trivialization i) ⟨p, e p v⟩).2 = ((B.trivialization i) ⟨p, v⟩).2) :
    IsSmoothMap B.totalManifold D.totalManifold (fun q => ⟨q.proj, e q.proj q.snd⟩) := by
  intro q
  obtain ⟨i, hi⟩ := B.covers q.proj
  have hp := B.projection_smooth q
  apply smoothAt_from_trivialization D B.totalManifold.smoothStructure.property.1
    i (hbase i ▸ hi) hp (trivializationCoordinates_smoothAt B i q hi) (fun _ => rfl)
  filter_upwards [hp.1.preimage_mem_nhds ((isOpen_baseSet B i).mem_nhds hi)] with y hy
  exact hcoord i y.proj hy y.snd

theorem pullback_comp_conditional :
    Specs.Geo06.SmoothBundleOperations.pullback_compType.{u,v,w,z,t} := by
  intro n m l r a b c M P Q _ _ _ S ι E _ _ _ B T U f g _hf _hg F H G
  let := F.space.topology
  let := H.space.topology
  let := G.space.topology
  have hbase : ∀ i, H.space.bundle.baseSet i = G.space.bundle.baseSet i := by
    intro i
    rw [H.baseSet, G.baseSet, F.baseSet]
    rfl
  have hcoord : ∀ i p, p ∈ H.space.bundle.baseSet i → ∀ v : E (f (g p)),
      ((G.space.bundle.trivialization i) ⟨p,v⟩).2 =
        ((H.space.bundle.trivialization i) ⟨p,v⟩).2 := by
    intro i p hp v
    have hpB : f (g p) ∈ B.baseSet i := by
      simpa only [H.baseSet, mem_preimage, Function.comp_apply] using hp
    have hpF : g p ∈ F.space.bundle.baseSet i := by
      simpa only [F.baseSet, mem_preimage] using hpB
    exact (G.coordinates i p hpF v).trans
      ((F.coordinates i (g p) hpB v).trans (H.coordinates i p hpB v).symm)
  constructor
  · exact @smooth_of_matching_coordinates l r c Q _ U ι (fun p => E (f (g p)))
      (fun p => E (f (g p))) _ _ _ _ H.space.topology G.space.topology
      H.space.bundle G.space.bundle (fun _ => id) hbase hcoord
  · exact @smooth_of_matching_coordinates l r c Q _ U ι (fun p => E (f (g p)))
      (fun p => E (f (g p))) _ _ _ _ G.space.topology H.space.topology
      G.space.bundle H.space.bundle (fun _ => id)
      (fun i => (hbase i).symm) (fun i p hp v => (hcoord i p ((hbase i).symm ▸ hp) v).symm)

/-- Fiber coordinates that differ from the local ones by constant linear
changes give a smooth global trivialization. -/
private def trivialization_of_constant_coordinates
    {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E)
    (e : (p : M) → E p ≃ₗ[ℝ] Euclidean r)
    (L : ι → Euclidean r ≃ₗ[ℝ] Euclidean r)
    (hL : ∀ i p (hp : p ∈ B.baseSet i) v, fiberCoordinates B i p hp v = L i (e p v)) :
    SmoothTrivialization B where
  coordinates := e
  smooth_forward := by
    intro q
    obtain ⟨i, hi⟩ := B.covers q.proj
    apply smoothAt_to_trivial B (B.projection_smooth q)
    have hv := (trivializationCoordinates_smoothAt B i q hi).postcomp
      ((L i).symm.toContinuousLinearEquiv.contDiff)
    apply hv.congr
    filter_upwards [(B.projection_smooth q).1.preimage_mem_nhds
      ((isOpen_baseSet B i).mem_nhds hi)] with y hy
    change (L i).symm (fiberCoordinates B i y.proj hy y.snd) = _
    rw [hL, LinearEquiv.symm_apply_apply]
  smooth_inverse := by
    intro q
    obtain ⟨i, hi⟩ := B.covers q.1
    apply smoothAt_from_trivialization B (trivialAtlas_isContDiffAtlas B) i hi
      (trivialAtlas_fst_smooth B q)
      (VectorSmoothAt.postcomp (trivialAtlas_snd_smooth B q) ((L i).toContinuousLinearEquiv.contDiff))
      (fun _ => rfl)
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_baseSet B i).mem_nhds hi)] with y hy
    change fiberCoordinates B i y.1 hy ((e y.1).symm y.2) = _
    rw [hL, LinearEquiv.apply_symm_apply]
    rfl

theorem exterior_zero_conditional : Specs.Geo06.SmoothBundleOperations.exterior_zeroType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B V
  classical
  let := V.space.topology
  let : Unique (Fin (r.choose 0)) := by rw [Nat.choose_zero_right]; infer_instance
  let line := (LinearEquiv.funUnique (Fin (r.choose 0)) ℝ ℝ).symm
  let e (p : M) := (exteriorPower.zeroEquiv ℝ (E p)).trans line
  let L := line.symm.trans ((exteriorPower.zeroEquiv ℝ (Euclidean r)).symm.trans V.modelEquiv)
  have hL (i : ι) (p : M) (hp : p ∈ V.space.bundle.baseSet i) (x : ⋀[ℝ]^0 (E p)) :
      fiberCoordinates V.space.bundle i p hp x = L (e p x) := by
    let gen := exteriorPower.ιMulti ℝ 0 (Fin.elim0 : Fin 0 → E p)
    have heq :
        x = (exteriorPower.zeroEquiv ℝ (E p) x) • gen := by
      apply (exteriorPower.zeroEquiv ℝ (E p)).injective
      simp [gen]
    have hg : fiberCoordinates V.space.bundle i p hp gen = L (e p gen) := by
      change ((V.space.bundle.trivialization i) ⟨p, exteriorPower.ιMulti ℝ 0 Fin.elim0⟩).2 = _
      rw [V.coordinates i p (V.baseSet i ▸ hp)]
      have hvec : (fun j : Fin 0 => ((B.trivialization i) ⟨p, Fin.elim0 j⟩).2) = Fin.elim0 :=
        funext (fun j => j.elim0)
      rw [hvec]
      simp only [L, e, gen, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        exteriorPower.zeroEquiv_ιMulti]
      congr 1
      apply (exteriorPower.zeroEquiv ℝ (Euclidean r)).injective
      simp
    conv_lhs => rw [heq, map_smul, hg]
    rw [← map_smul, ← map_smul, ← heq]
  refine ⟨trivialization_of_constant_coordinates V.space.bundle e (fun _ => L) hL, ?_⟩
  intro p v j
  change line (exteriorPower.zeroEquiv ℝ (E p) v) j = _
  rfl

theorem exterior_above_rank_conditional :
    Specs.Geo06.SmoothBundleOperations.exterior_above_rankType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B k V hk
  classical
  let := V.space.topology
  let : Subsingleton (Euclidean (r.choose k)) := by
    rw [Nat.choose_eq_zero_of_lt hk]
    infer_instance
  let i (p : M) := Classical.choose (V.space.bundle.covers p)
  let e (p : M) := fiberCoordinates V.space.bundle (i p) p
    (Classical.choose_spec (V.space.bundle.covers p))
  exact ⟨fun p v => (e p).injective (Subsingleton.elim _ _),
    ⟨trivialization_of_constant_coordinates V.space.bundle e (fun _ => LinearEquiv.refl ℝ _)
      (fun _ _ _ _ => Subsingleton.elim _ _)⟩⟩

end Geo06.SmoothBundleOperations

universe v8_closure_7fa51d2f93e47326_u0 v8_closure_7fa51d2f93e47326_u1 v8_closure_7fa51d2f93e47326_u2 v8_closure_7fa51d2f93e47326_u3 v8_closure_7fa51d2f93e47326_u4
theorem _root_.«Geo06».«SmoothBundleOperations».«exists_directSum» : _root_.«Specs».«Geo06».«SmoothBundleOperations».«exists_directSumType».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2, v8_closure_7fa51d2f93e47326_u3, v8_closure_7fa51d2f93e47326_u4} :=
  @_root_.«Geo06».«SmoothBundleOperations».«exists_directSum_conditional».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2, v8_closure_7fa51d2f93e47326_u3, v8_closure_7fa51d2f93e47326_u4} (@_root_.«Geo06».«SmoothBundleGluing».«exists_gluedBundle_fromOverlap».{v8_closure_7fa51d2f93e47326_u0, (max v8_closure_7fa51d2f93e47326_u1 v8_closure_7fa51d2f93e47326_u4)})
theorem _root_.«Geo06».«SmoothBundleOperations».«exists_dual» : _root_.«Specs».«Geo06».«SmoothBundleOperations».«exists_dualType».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2} :=
  @_root_.«Geo06».«SmoothBundleOperations».«exists_dual_conditional».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2} (@_root_.«Geo06».«SmoothBundleGluing».«exists_gluedBundle_fromOverlap».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1})
theorem _root_.«Geo06».«SmoothBundleOperations».«exists_exterior» : _root_.«Specs».«Geo06».«SmoothBundleOperations».«exists_exteriorType».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2} :=
  @_root_.«Geo06».«SmoothBundleOperations».«exists_exterior_conditional».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2} (@_root_.«Geo06».«SmoothBundleGluing».«exists_gluedBundle_fromOverlap».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1})
theorem _root_.«Geo06».«SmoothBundleOperations».«exists_pullback» : _root_.«Specs».«Geo06».«SmoothBundleOperations».«exists_pullbackType».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2, v8_closure_7fa51d2f93e47326_u3} :=
  @_root_.«Geo06».«SmoothBundleOperations».«exists_pullback_conditional».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2, v8_closure_7fa51d2f93e47326_u3} (@_root_.«Geo06».«SmoothBundleGluing».«exists_gluedBundle_fromOverlap».{v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u3})
theorem _root_.«Geo06».«SmoothBundleOperations».«exists_tensor» : _root_.«Specs».«Geo06».«SmoothBundleOperations».«exists_tensorType».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2, v8_closure_7fa51d2f93e47326_u3, v8_closure_7fa51d2f93e47326_u4} :=
  @_root_.«Geo06».«SmoothBundleOperations».«exists_tensor_conditional».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2, v8_closure_7fa51d2f93e47326_u3, v8_closure_7fa51d2f93e47326_u4} (@_root_.«Geo06».«SmoothBundleGluing».«exists_gluedBundle_fromOverlap».{v8_closure_7fa51d2f93e47326_u0, (max v8_closure_7fa51d2f93e47326_u1 v8_closure_7fa51d2f93e47326_u4)})
theorem _root_.«Geo06».«SmoothBundleOperations».«exterior_above_rank» : _root_.«Specs».«Geo06».«SmoothBundleOperations».«exterior_above_rankType».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2} :=
  @_root_.«Geo06».«SmoothBundleOperations».«exterior_above_rank_conditional».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2}
theorem _root_.«Geo06».«SmoothBundleOperations».«exterior_zero» : _root_.«Specs».«Geo06».«SmoothBundleOperations».«exterior_zeroType».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2} :=
  @_root_.«Geo06».«SmoothBundleOperations».«exterior_zero_conditional».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2}
theorem _root_.«Geo06».«SmoothBundleOperations».«pullback_comp» : _root_.«Specs».«Geo06».«SmoothBundleOperations».«pullback_compType».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2, v8_closure_7fa51d2f93e47326_u3, v8_closure_7fa51d2f93e47326_u4} :=
  @_root_.«Geo06».«SmoothBundleOperations».«pullback_comp_conditional».{v8_closure_7fa51d2f93e47326_u0, v8_closure_7fa51d2f93e47326_u1, v8_closure_7fa51d2f93e47326_u2, v8_closure_7fa51d2f93e47326_u3, v8_closure_7fa51d2f93e47326_u4}
