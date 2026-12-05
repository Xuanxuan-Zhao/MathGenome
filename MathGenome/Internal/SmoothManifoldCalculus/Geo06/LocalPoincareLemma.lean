import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.LocalPoincareLemma
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormHomotopyOperator
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorAlgebra

/-! The local Poincaré lemma via the straight-line homotopy of a chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Geo06.LocalPoincareLemma

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.HomotopyData SmoothManifolds.FormPullbackData
open Specs.Geo06.DeRhamComplex Specs.Geo06.LocalPoincareLemma
open Set Filter
open scoped Topology

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

section Contraction
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]

private def segmentPoint (q x : Euclidean n) (t : ℝ) : Euclidean n :=
  (1-t) • q + t • x

private theorem segmentPoint_contDiff (q : Euclidean n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Euclidean n × ℝ => segmentPoint q z.1 z.2) :=
  (contDiff_const.sub contDiff_snd).smul contDiff_const |>.add
    (contDiff_snd.smul contDiff_fst)

private theorem init_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (Fin.init : Euclidean (n+1) → Euclidean n) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) i.castSucc

variable (c : ModelChart n a M) (hsource : c.source = univ)
  (q : ModelSpace n a) (hstar : StarConvex ℝ q.val (Subtype.val '' c.target))

include hsource hstar in
private theorem segment_mem (p : M) (t : UnitInterval) :
    segmentPoint q.val (c p).val t.val ∈ Subtype.val '' c.target :=
  hstar ⟨c p, c.map_source (hsource ▸ mem_univ p), rfl⟩
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val)

private def segmentInModel (z : M × UnitInterval) : ModelSpace n a :=
  ⟨segmentPoint q.val (c z.1).val z.2.val, by
    obtain ⟨y, _, hy⟩ := segment_mem c hsource q hstar z.1 z.2
    exact hy ▸ y.property⟩

private theorem segmentInModel_mem (z : M × UnitInterval) :
    segmentInModel c hsource q hstar z ∈ c.target := by
  obtain ⟨y, hy, he⟩ := segment_mem c hsource q hstar z.1 z.2
  exact (Subtype.ext he : y = segmentInModel c hsource q hstar z) ▸ hy

private def contraction (z : M × UnitInterval) : M :=
  c.symm (segmentInModel c hsource q hstar z)

private theorem contraction_coord (z : M × UnitInterval) :
    (c (contraction c hsource q hstar z)).val = segmentPoint q.val (c z.1).val z.2.val :=
  congrArg Subtype.val (c.right_inv (segmentInModel_mem c hsource q hstar z))

private theorem contraction_continuous :
    Continuous (contraction c hsource q hstar) := by
  have hc : Continuous c := continuousOn_univ.mp (hsource ▸ c.continuousOn)
  have hmodel : Continuous (segmentInModel c hsource q hstar) :=
    ((segmentPoint_contDiff q.val).continuous.comp
      ((continuous_subtype_val.comp (hc.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  exact c.symm.continuousOn.comp_continuous hmodel (segmentInModel_mem c hsource q hstar)

private theorem contraction_initial (p : M) :
    contraction c hsource q hstar (p, initialTime) = c.symm q := by
  apply congrArg c.symm
  apply Subtype.ext
  simp [segmentInModel, segmentPoint, initialTime]

private theorem contraction_final (p : M) :
    contraction c hsource q hstar (p, finalTime) = p := by
  have he : segmentInModel c hsource q hstar (p, finalTime) = c p :=
    Subtype.ext (by simp [segmentInModel, segmentPoint, finalTime])
  exact (congrArg c.symm he).trans (c.left_inv (hsource ▸ mem_univ p))

/-- Compose the spatial chart transitions with the ambient polynomial for the
segment, leaving the cylinder time coordinate unchanged. -/
private theorem contraction_smooth {S : SmoothManifold n a M}
    (hc : c ∈ S.smoothStructure.val) :
    IsSmoothHomotopy S S (contraction c hsource q hstar) := by
  let F := contraction c hsource q hstar
  refine ⟨contraction_continuous c hsource q hstar, ?_⟩
  intro e he d hd z
  have hcsource (p : M) : p ∈ c.source := hsource ▸ mem_univ p
  have htransition {e' d' : ModelChart n a M} {p : M}
      (hp : p ∈ e'.source) (hp' : p ∈ d'.source) :
      e' p ∈ (e'.symm.trans d').source := by
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨e'.map_source hp, by simpa only [e'.left_inv hp] using hp'⟩
  obtain ⟨U, hU, hzU, G, hG, hGe⟩ :=
    (S.smoothStructure.property.1.2 e he c hc).1 (e z.val.1)
      (htransition z.property.1 (hcsource _))
  obtain ⟨V, hV, hzV, H, hH, hHe⟩ :=
    (S.smoothStructure.property.1.2 c hc d hd).1 (c (F z.val))
      (htransition (hcsource _) z.property.2)
  let W := (Fin.init : Euclidean (n+1) → Euclidean n) ⁻¹' U
  have hW : IsOpen W := hU.preimage init_contDiff.continuous
  let g : Euclidean (n+1) → Euclidean n :=
    fun y => segmentPoint q.val (G (Fin.init y)) (y (Fin.last n))
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g W := by
    exact (segmentPoint_contDiff q.val).contDiffOn.comp
      ((hG.comp init_contDiff.contDiffOn (fun _ hy => hy)).prodMk
        ((contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) (Fin.last n)).contDiffOn))
      (mapsTo_univ _ _)
  have hg_eq (y : M × UnitInterval) (hy : y.1 ∈ e.source)
      (hyU : (e y.1).val ∈ U) :
      g (Fin.snoc (e y.1).val y.2.val) = (c (F y)).val := by
    have heq := hGe (e y.1) (htransition hy (hcsource _)) hyU
    change G (e y.1).val = (c (e.symm (e y.1))).val at heq
    rw [e.left_inv hy] at heq
    simpa only [g, Fin.init_snoc, Fin.snoc_last, heq] using
      (contraction_coord c hsource q hstar y).symm
  refine ⟨W ∩ g ⁻¹' V, hg.continuousOn.isOpen_inter_preimage hW hV, ?_,
    H ∘ g, hH.comp (hg.mono inter_subset_left) (fun _ hy => hy.2), ?_⟩
  · exact ⟨by simpa only [W, mem_preimage, Fin.init_snoc] using hzU,
      show g (Fin.snoc (e z.val.1).val z.val.2.val) ∈ V by
        rw [hg_eq z.val z.property.1 hzU]
        exact hzV⟩
  · intro y hy
    have hyU : (e y.val.1).val ∈ U := by
      simpa only [W, mem_preimage, Fin.init_snoc] using hy.1
    have hgy := hg_eq y.val y.property.1 hyU
    have hyV : (c (F y.val)).val ∈ V := hgy ▸ hy.2
    have heq := hHe (c (F y.val)) (htransition (hcsource _) y.property.2) hyV
    change H _ = (d (c.symm (c (F y.val)))).val at heq
    rw [c.left_inv (hcsource _)] at heq
    exact (congrArg H hgy).trans heq

end Contraction

section Exactness
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private theorem constant_differential (q p : M) :
    IsDifferential S S (fun _ : M => q) p
      (0 : TangentSpace S p →ₗ[ℝ] TangentSpace S q) := by
  intro v g h f hf hh
  have heq : h = algebraMap ℝ (SmoothGerm S p) (f q) := Subtype.ext hh.symm
  rw [heq, SmoothManifolds.derivation_kills_constants]
  rfl

private theorem constant_pullback_zero (C : CotangentBundle S) (q : M) (k : ℕ)
    (ω : Field S (k+1)) {f : M → M} (hf : f = fun _ => q)
    (L : ∀ p, TangentSpace S p →ₗ[ℝ] TangentSpace S (f p))
    (hL : ∀ p, IsDifferential S S f p (L p)) :
    pullbackField S S f L ω = 0 := by
  subst f
  have h0 : IsSmoothMap S S (fun _ : M => q) := by
    intro p
    refine ⟨continuousAt_const, ?_⟩
    intro c hc d hd hp hq
    exact ⟨univ, isOpen_univ, mem_univ _, fun _ => (d q).val,
      contDiffOn_const, Eventually.of_forall (fun _ => rfl)⟩
  have e : L = fun _ => 0 := by
    funext p
    obtain ⟨D, _, hD⟩ := SmoothManifolds.differential_exists S S _ h0 p
    exact (hD _ (hL p)).trans (hD _ (constant_differential q p)).symm
  rw [e]
  funext p
  apply (SmoothManifolds.CartanData.evaluationEquiv C.tangent.fiberCoordinates p (k+1)).injective
  change evaluate (TangentSpace S p) (k+1)
      (pullbackField S S (fun _ : M => q) (fun _ => 0) ω p) =
    evaluate (TangentSpace S p) (k+1) 0
  rw [map_zero]
  apply AlternatingMap.ext
  intro v
  rw [Geo06.FormPullback.pullback_apply]
  exact (evaluate (TangentSpace S q) (k+1) (ω q)).map_coord_zero 0 rfl

private theorem identity_pullback {f : M → M} (hf : f = id)
    (L : ∀ p, TangentSpace S p →ₗ[ℝ] TangentSpace S (f p))
    (hL : ∀ p, IsDifferential S S f p (L p)) {k : ℕ} (ω : Field S k) :
    pullbackField S S f L ω = ω := by
  subst f
  exact Geo06.FormPullback.pullback_id S L hL k ω

theorem star_shaped_chart : star_shaped_chartType.{u} := by
  intro n a M _ S C B K c hc hsource q _ hstar k ω hω
  let F := contraction c hsource q hstar
  obtain ⟨O⟩ := Geo06.FormHomotopyOperator.homotopy_operator_of_calculi K K F
    (contraction_smooth c hsource q hstar hc)
  have h0 : alpha O.differential ω.val initialTime = 0 :=
    constant_pullback_zero C (c.symm q) k ω.val
      (funext (contraction_initial c hsource q hstar)) _
      (O.differential.spatial_correct initialTime)
  have h1 : alpha O.differential ω.val finalTime = ω.val :=
    identity_pullback (funext (contraction_final c hsource q hstar)) _
      (O.differential.spatial_correct finalTime) ω.val
  refine ⟨O.integrate k ω, Subtype.ext ?_⟩
  simpa only [hω, map_zero, Submodule.coe_zero, add_zero, h0, h1, sub_zero]
    using O.chain.1 k ω

end Exactness

theorem star_shaped_euclidean : star_shaped_euclideanType := by
  intro n U hU q hq hstar
  let : Nonempty U := ⟨⟨q, hq⟩⟩
  let f : U → ModelSpace n .euclidean :=
    (Geo06.ManifoldModels.euclideanModelHomeomorph n).symm ∘ Subtype.val
  have hf : Topology.IsOpenEmbedding f :=
    (Geo06.ManifoldModels.euclideanModelHomeomorph n).symm.isOpenEmbedding.comp
      hU.isOpenEmbedding_subtypeVal
  let c : ModelChart n .euclidean U := hf.toOpenPartialHomeomorph f
  have hs : c.source = univ := hf.toOpenPartialHomeomorph_source f
  have hcoord (x : U) : (c x).val = x.val := rfl
  have hcover : IsAtlas ({c} : Set (ModelChart n .euclidean U)) :=
    fun x => ⟨c, mem_singleton c, by simp [hs]⟩
  have hA : IsContDiffAtlas (⊤ : ℕ∞) ({c} : Set (ModelChart n .euclidean U)) := by
    refine ⟨hcover, ?_⟩
    intro e he d hd
    rw [mem_singleton_iff.mp he, mem_singleton_iff.mp hd]
    exact SmoothManifolds.contDiffCompatible_of_germs
      (fun p _ _ => SmoothManifolds.LocalCoordinateExtension.self _ _ p)
      (fun p _ _ => SmoothManifolds.LocalCoordinateExtension.self _ _ p)
  let S : SmoothManifold n .euclidean U :=
    ⟨⟨inferInstance, inferInstance, {c}, hcover⟩,
      ⟨maximalExtension (⊤ : ℕ∞) {c}, SmoothManifolds.maximalExtension_isMaximal hA⟩⟩
  have hc : c ∈ S.smoothStructure.val :=
    SmoothManifolds.subset_maximalExtension hA (mem_singleton c)
  have himage : Subtype.val '' c.target = U := by
    rw [← c.image_source_eq_target, image_image]
    simp only [hs, image_univ, hcoord, Subtype.range_coe]
  refine ⟨S, c, hs, hcoord, rfl, ?_⟩
  intro C B K
  have hqc : c ⟨q, hq⟩ ∈ c.target := c.map_source (by simp [hs])
  apply star_shaped_chart K c hc hs (c ⟨q, hq⟩) hqc
  simpa only [himage, hcoord] using hstar

theorem chart_primitives : chart_primitivesType.{u} := by
  intro n a M _ S C B K c hc V hV hVc q hq hstar
  let s := chartPreimage c V
  have hs : IsOpen s := c.isOpen_inter_preimage hV
  let U := Geo06.DeRhamComplex.openSubset S s hs
  have hne : Nonempty s := ⟨⟨c.symm q, c.map_target (hVc hq),
    show c (c.symm q) ∈ V by rwa [c.right_inv (hVc hq)]⟩⟩
  let e := c.subtypeRestr (s := ⟨s, hs⟩) hne
  have he : e ∈ U.manifold.smoothStructure.val := by
    rw [U.induced]
    apply SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 s hs)
    exact ⟨hne, c, hc, rfl⟩
  have hes : e.source = univ := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact eq_univ_of_forall fun x => x.property.1
  have het : e.target = V := by
    ext y
    constructor
    · intro hy
      have hx : c (e.symm y).val ∈ V := (e.symm y).property.2
      change e (e.symm y) ∈ V at hx
      rwa [e.right_inv hy] at hx
    · intro hy
      have hyc := hVc hy
      have hys : c.symm y ∈ s := ⟨c.map_target hyc,
        show c (c.symm y) ∈ V by rwa [c.right_inv hyc]⟩
      have h := c.map_subtype_source (s := ⟨s, hs⟩) hne
        (x := ⟨c.symm y, hys⟩) hys.1
      rwa [c.right_inv hyc] at h
  obtain ⟨A, E, ⟨J⟩⟩ := Geo06.DeRhamComplex.manifold_calculus_exists U.manifold
  let P := Geo06.DeRhamComplex.restriction U K A E J
  have hexact := star_shaped_chart J e he hes q (het ▸ hq) (het ▸ hstar)
  refine ⟨hs, U, A, E, J, P, fun k ω hω => hexact k (P.forms (k+1) ω) ?_⟩
  rw [← P.comm, hω, map_zero]

theorem local_primitives : local_primitivesType.{u} := by
  intro n a M _ S C B K c hc x hx
  dsimp only
  have hcx := c.map_source hx
  obtain ⟨W, hW, hWe⟩ := (Topology.IsInducing.subtypeVal
    (t := modelSet n a)).isOpen_iff.mp c.open_target
  have hxW : (c x).val ∈ W := by
    change c x ∈ Subtype.val ⁻¹' W
    rwa [hWe]
  let e := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm
  have hOpen : IsOpen (e.symm ⁻¹' W) := hW.preimage e.symm.continuous
  have hCenter : e (c x).val ∈ e.symm ⁻¹' W := by
    change e.symm (e (c x).val) ∈ W
    simpa only [e.symm_apply_apply] using hxW
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hCenter)
  refine ⟨⟨r, hr, ?_⟩, ?_⟩
  · rw [← hWe]
    intro y hy
    have hy' : e y.val ∈ Metric.ball (e (c x).val) r := hy
    have hyW : e.symm (e y.val) ∈ W := hball hy'
    change y.val ∈ W
    simpa only [e.symm_apply_apply] using hyW
  · intro r hr hsub
    let V : Set (ModelSpace n a) := Subtype.val ⁻¹' coordinateBall (c x).val r
    have hCenter : e (c x).val ∈ Metric.ball (e (c x).val) r := Metric.mem_ball_self hr
    have hq : c x ∈ V := hCenter
    have hOpen : IsOpen V :=
      (Metric.isOpen_ball.preimage e.continuous).preimage continuous_subtype_val
    refine ⟨⟨hx, hq⟩, chart_primitives K c hc V hOpen hsub (c x) hq ?_⟩
    change StarConvex ℝ (c x).val
      (Subtype.val '' ((Subtype.val : ModelSpace n a → Euclidean n) ⁻¹' coordinateBall (c x).val r))
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
    have hConvex : Convex ℝ (coordinateBall (c x).val r) :=
      (convex_ball (e (c x).val) r).linear_preimage e.toLinearEquiv.toLinearMap
    exact (hConvex.inter (SmoothManifolds.convex_modelSet n a)).starConvex
      ⟨hCenter, (c x).property⟩

theorem forms_above_dimension : forms_above_dimensionType.{u} := by
  intro n a M _ S C B K k hk ω
  apply Subtype.ext
  funext p
  obtain ⟨hfin, hdim⟩ := Geo06.TangentDerivations.tangent_dimension S p
  let := hfin
  exact Geo06.ExteriorAlgebra.above_dimension (TangentSpace S p) k (by rw [hdim]; exact hk) (ω.val p)

end Geo06.LocalPoincareLemma
