import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ChartSmooth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Smooth
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanTubular

open private lift project lift_analytic project_lift lift_project localExtension
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01

namespace JointGeometry.ChartSmooth

open Set Filter
open SmoothManifolds (contDiffCompatible_of_germs subset_maximalExtension
  maximalExtension_isMaximal exists_product_smoothManifold productAtlas_isContDiffAtlas
  manifoldContDiffAt_iff_oneChart)
open JointGeometry.Nash
open SmoothManifolds.ModelData (ModelChart ModelSpace)
open SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.ProductData
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.FiniteRegularityData
open Specs.JointGeometry.ChartSmooth
open scoped Topology ContDiff

noncomputable section

variable {n d k : ℕ} {M : Set (Euclidean n)}

private def modelPoint (u : RealAffine.Point d) : ModelSpace d .euclidean :=
  ⟨u, Set.mem_univ _⟩

private def graphChart (c : AnalyticGraphChart M d k) (h : c.base.Nonempty) :
    ModelChart d .euclidean M := by
  classical
  let back : ModelSpace d .euclidean → M := fun y =>
    if hy : (coordinates d).symm y.val ∈ c.base then c.param ⟨_, hy⟩
    else c.param ⟨h.choose, h.choose_spec⟩
  have hb (y : ModelSpace d .euclidean) (hy : (coordinates d).symm y.val ∈ c.base) :
      back y = c.param ⟨_, hy⟩ := dite_eq_left hy
  refine
    { toFun := fun x => modelPoint (coordinates d (c.split x.val).1)
      invFun := back
      source := Subtype.val ⁻¹' c.ambient
      target := Subtype.val ⁻¹' ((coordinates d).symm ⁻¹' c.base)
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := c.isOpen_ambient.preimage continuous_subtype_val
      open_target := (c.isOpen_base.preimage (coordinates d).symm.continuous).preimage
        continuous_subtype_val
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro x hx
    change (coordinates d).symm (coordinates d (c.split x.val).1) ∈ c.base
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact c.fst_mem_base hx
  · intro y hy
    rw [show back y = c.param ⟨_, hy⟩ from hb y hy]
    exact c.param_mem_ambient _
  · intro x hx
    let u := (c.split x.val).1
    have hu : u ∈ c.base := c.fst_mem_base hx
    have hv : (coordinates d).symm (coordinates d u) ∈ c.base := by simpa
    rw [hb _ hv]
    apply Subtype.ext
    change lift c ((coordinates d).symm (coordinates d u)) = x.val
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact lift_project c ⟨x.property, hx⟩
  · intro y hy
    apply Subtype.ext
    change (coordinates d) (c.split (back y).val).1 = y.val
    rw [hb _ hy]
    change (coordinates d) (c.split (lift c ((coordinates d).symm y.val))).1 = y.val
    rw [show (c.split (lift c ((coordinates d).symm y.val))).1 =
      (coordinates d).symm y.val from project_lift c _,
      ContinuousLinearEquiv.apply_symm_apply]
  · exact ((coordinates d).continuous.comp
      (continuous_fst.comp (c.split.continuous.comp continuous_subtype_val))).subtype_mk _
      |>.continuousOn
  · apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    let projectBase := fun a : ModelSpace d .euclidean => (coordinates d).symm a.val
    have hc : Continuous projectBase :=
      (coordinates d).symm.continuous.comp continuous_subtype_val
    have hg : ContinuousOn (lift c ∘ projectBase) (projectBase ⁻¹' c.base) :=
      (lift_analytic c).continuousOn.comp hc.continuousOn (fun _ hy => hy)
    exact hg.congr (fun y hy => congrArg Subtype.val (hb y hy))

private theorem graphChart_represents (c : AnalyticGraphChart M d k) (h : c.base.Nonempty) :
    Represents c (graphChart c h) := by
  refine ⟨rfl, rfl, fun _ _ => rfl, ?_⟩
  intro a ha
  classical
  change (if ht : (coordinates d).symm a.val ∈ c.base then c.param ⟨_, ht⟩
    else c.param ⟨h.choose, h.choose_spec⟩).val = _
  change (coordinates d).symm a.val ∈ c.base at ha
  rw [dite_eq_left ha]
  rfl

private def paramExtension (c : AnalyticGraphChart M d k)
    (u : RealAffine.Point d) : Euclidean n :=
  lift c ((coordinates d).symm u)

private theorem paramExtension_analytic (c : AnalyticGraphChart M d k)
    (x : RealAffine.Point d) (hx : (coordinates d).symm x ∈ c.base) :
    AnalyticAt ℝ (paramExtension c) x :=
  (lift_analytic c _ hx).comp ((coordinates d).symm.toContinuousLinearMap.analyticAt _)

private theorem paramExtension_eventually (c : AnalyticGraphChart M d k)
    (e : ModelChart d .euclidean M) (he : Represents c e) {x : M} (hx : x ∈ e.source) :
    (fun y => paramExtension c (e y).val) =ᶠ[𝓝 x] Subtype.val := by
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  rw [he.2.2.1 y hy]
  change lift c ((coordinates d).symm (coordinates d (c.split y.val).1)) = y.val
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [he.1] at hy
  exact lift_project c ⟨y.property, hy⟩

private theorem paramExtension_at (c : AnalyticGraphChart M d k)
    (e : ModelChart d .euclidean M) (he : Represents c e) {x : M} (hx : x ∈ e.source) :
    AnalyticAt ℝ (paramExtension c) (e x).val := by
  apply paramExtension_analytic
  have ht := e.map_source hx
  rw [he.2.1] at ht
  exact ht

private theorem extension_of_analyticAt {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {x : X} {i : X → RealAffine.Point a} {g : X → RealAffine.Point b}
    {F : RealAffine.Point a → RealAffine.Point b} (hF : AnalyticAt ℝ F (i x))
    (heq : (fun y => F (i y)) =ᶠ[𝓝 x] g) :
    LocalCoordinateExtension ⊤ i g x := by
  obtain ⟨U, hU, hxU, hFU⟩ := mem_nhds_iff.mp hF.eventually_analyticAt
  exact ⟨U, hxU, hFU, F, (show AnalyticOnNhd ℝ F U from fun y hy => hU hy).contDiffOn_of_completeSpace, heq⟩

theorem graphTransitions : graphTransitionsType := by
  intro n d k l M c b e f he hf
  have localTransition {k l : ℕ} (c : AnalyticGraphChart M d k) (b : AnalyticGraphChart M d l)
      (e f : ModelChart d .euclidean M) (he : Represents c e) (hf : Represents b f)
      (x : M) (hx : x ∈ e.source) (hfx : x ∈ f.source) :
      ChartContDiffAt ⊤ e f id x := by
    let L := (coordinates d).toContinuousLinearMap.comp (project b)
    apply extension_of_analyticAt (x := x) (i := fun y => (e y).val)
      ((L.analyticAt _).comp (paramExtension_at c e he hx))
    filter_upwards [paramExtension_eventually c e he hx, f.open_source.mem_nhds hfx] with y hy hyf
    change L (paramExtension c (e y).val) = (f y).val
    rw [hy, hf.2.2.1 y hyf]
    rfl
  exact contDiffCompatible_of_germs (localTransition c b e f he hf)
    (localTransition b c f e hf he)

private def graphAtlas (M : Set (Euclidean n)) (d : ℕ) : Set (ModelChart d .euclidean M) :=
  {e | ∃ (k : ℕ) (c : AnalyticGraphChart M d k), Represents c e}

private theorem graphAtlas_smooth (hM : IsEmbeddedAnalyticManifoldOfDim M d) :
    IsContDiffAtlas ⊤ (graphAtlas M d) := by
  constructor
  · intro x
    obtain ⟨k, c, hc⟩ := hM x
    let h : c.base.Nonempty := ⟨_, c.fst_mem_base hc⟩
    exact ⟨graphChart c h, ⟨k, c, graphChart_represents c h⟩, hc⟩
  · rintro e ⟨k, c, hc⟩ f ⟨l, b, hb⟩
    exact graphTransitions c b e f hc hb

private def graphManifold (hM : IsEmbeddedAnalyticManifoldOfDim M d) :
    JointGeometry.Smooth.Manifold d .euclidean M where
  topologicalManifold := ⟨inferInstance, inferInstance, graphAtlas M d, (graphAtlas_smooth hM).1⟩
  smoothStructure := ⟨_, maximalExtension_isMaximal (graphAtlas_smooth hM)⟩

private theorem graphManifold_hasGraph (hM : IsEmbeddedAnalyticManifoldOfDim M d) :
    IsGraphSmooth (graphManifold hM) :=
  fun c h => ⟨graphChart c h, subset_maximalExtension (graphAtlas_smooth hM)
    ⟨_, c, graphChart_represents c h⟩, graphChart_represents c h⟩

theorem analyticSmooth : analyticSmoothType := by
  intro n m d e M N S T hS hT hM hN f hf x
  obtain ⟨U, F, hU, hxU, hF, hEq⟩ := localExtension hf x
  have hEv : (fun y : M => F y.val) =ᶠ[𝓝 x] (fun y => (f y).val) := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)]
      with y hy using hEq y hy
  have hcont : ContinuousAt f x := by
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    exact ((hF x.val hxU).continuousAt.comp continuous_subtype_val.continuousAt).congr hEv
  obtain ⟨k, c, hc⟩ := hM x
  obtain ⟨l, b, hb⟩ := hN (f x)
  obtain ⟨u, hu, hcu⟩ := hS c ⟨_, c.fst_mem_base hc⟩
  obtain ⟨v, hv, hbv⟩ := hT b ⟨_, b.fst_mem_base hb⟩
  have hxu : x ∈ u.source := hcu.1.symm ▸ hc
  have hxv : f x ∈ v.source := hbv.1.symm ▸ hb
  apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
    T.smoothStructure.property.1 f x).mpr
  refine ⟨hcont, u, hu, v, hv, hxu, hxv, ?_⟩
  let L := (coordinates e).toContinuousLinearMap.comp (project b)
  have hx : paramExtension c (u x).val = x.val :=
    (paramExtension_eventually c u hcu hxu).eq_of_nhds
  have hFc : AnalyticAt ℝ F (paramExtension c (u x).val) := hx ▸ hF x.val hxU
  apply extension_of_analyticAt (x := x) (i := fun y => (u y).val)
    ((L.analyticAt _).comp (hFc.comp (paramExtension_at c u hcu hxu)))
  filter_upwards [paramExtension_eventually c u hcu hxu, hEv,
    hcont.preimage_mem_nhds (v.open_source.mem_nhds hxv)] with y hy hFy hyv
  change L (F (paramExtension c (u y).val)) = (v (f y)).val
  rw [hy, hFy, hbv.2.2.1 _ hyv]
  rfl

theorem nashDiffeomorph : nashDiffeomorphType := by
  intro n m d e M N S T hS hT hM hN f hf
  exact ⟨⟨f, analyticSmooth S T hS hT hM hN f hf.1.2.2.1,
    analyticSmooth T S hT hS hN hM f.symm hf.2.2.2.1⟩, rfl⟩

private theorem inclusion_smooth (hM : IsEmbeddedAnalyticManifoldOfDim M d)
    (S : JointGeometry.Smooth.Manifold d .euclidean M) (hS : IsGraphSmooth S)
    (T : JointGeometry.Smooth.Manifold n .euclidean (RealAffine.Point n))
    (hT : euclideanChart n ∈ T.smoothStructure.val) :
    JointGeometry.Smooth.IsSmoothMap S T (fun x => coordinates n x.val) := by
  intro x
  obtain ⟨k, c, hc⟩ := hM x
  obtain ⟨u, hu, hcu⟩ := hS c ⟨_, c.fst_mem_base hc⟩
  have hxu : x ∈ u.source := hcu.1.symm ▸ hc
  apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
    T.smoothStructure.property.1 _ x).mpr
  refine ⟨((coordinates n).continuous.comp continuous_subtype_val).continuousAt,
    u, hu, euclideanChart n, hT, hxu, mem_univ _, ?_⟩
  exact extension_of_analyticAt ((coordinates n).toContinuousLinearMap.analyticAt _
    |>.comp (paramExtension_at c u hcu hxu))
    ((paramExtension_eventually c u hcu hxu).fun_comp (coordinates n))

private theorem inclusion_tangent (S : JointGeometry.Smooth.Manifold d .euclidean M)
    (hS : IsGraphSmooth S) (T : JointGeometry.Smooth.Manifold n .euclidean (RealAffine.Point n))
    (hT : euclideanChart n ∈ T.smoothStructure.val)
    (hj : JointGeometry.Smooth.IsSmoothMap S T (fun x => coordinates n x.val))
    (c : AnalyticGraphChart M d k) (x : M) (hx : x.val ∈ c.ambient) :
    JointGeometry.Smooth.ambientTangent S (fun y => coordinates n y.val) x = graphTangent c x := by
  obtain ⟨e, he, hce⟩ := hS c ⟨_, c.fst_mem_base hx⟩
  have hxe : x ∈ e.source := hce.1.symm ▸ hx
  let G := fun a => coordinates n (lift c a)
  have hG : DifferentiableAt ℝ G (c.split x.val).1 :=
    (((coordinates n).toContinuousLinearMap.analyticAt _).comp
      (lift_analytic c _ (c.fst_mem_base hx))).differentiableAt
  have heq : (coordinates d).symm (e x).val = (c.split x.val).1 := by
    rw [hce.2.2.1 x hxe, ContinuousLinearEquiv.symm_apply_apply]
  -- Use the extension derivative in this graph chart and remove the
  -- invertible change from tuple coordinates to Euclidean coordinates.
  have hExt : HasFDerivAt G (fderiv ℝ G (c.split x.val).1) ((coordinates d).symm (e x).val) :=
    heq.symm ▸ hG.hasFDerivAt
  have hL := hExt.comp (e x).val (coordinates d).symm.toContinuousLinearMap.hasFDerivAt
  rw [show JointGeometry.Smooth.ambientTangent S (fun y => coordinates n y.val) x =
    LinearMap.range (chartDerivative e (euclideanChart n) (fun y => coordinates n y.val) x).toLinearMap
      from SmoothManifolds.EuclideanTubular.ambientTangent_eq_chart S _ T hT hj x e he hxe]
  change LinearMap.range (coordinateDerivative e (fun y => coordinates n y.val) x).toLinearMap = _
  rw [SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e (fun y => coordinates n y.val) x hxe _
    ⟨G ∘ (coordinates d).symm, hL,
      (paramExtension_eventually c e hce hxe).fun_comp (coordinates n)⟩]
  change LinearMap.range ((fderiv ℝ G (c.split x.val).1).toLinearMap.comp
    (coordinates d).symm.toLinearEquiv.toLinearMap) = LinearMap.range (fderiv ℝ G _).toLinearMap
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    (coordinates d).symm.surjective)

theorem embeddedSmooth : embeddedSmoothType := by
  intro n d M hM
  let S := graphManifold hM
  have hS : IsGraphSmooth S := graphManifold_hasGraph hM
  obtain ⟨T, hT⟩ := JointGeometry.Smooth.euclideanAtlasExists n
  have hj := inclusion_smooth hM S hS T hT
  exact ⟨S, hS, T, hT, hj, fun c x hx => inclusion_tangent S hS T hT hj c x hx⟩


private theorem lift_mem (c : AnalyticGraphChart M d k) {a : Euclidean d} (ha : a ∈ c.base) :
    lift c a ∈ M ∩ c.ambient :=
  ⟨(c.param ⟨a, ha⟩).property, c.param_mem_ambient ⟨a, ha⟩⟩

private theorem lift_derivative_injective (c : AnalyticGraphChart M d k)
    {a : Euclidean d} (ha : a ∈ c.base) :
    Function.Injective (fderiv ℝ (lift c) a) := by
  have h := (project c).hasFDerivAt.comp a ((lift_analytic c a ha).differentiableAt.hasFDerivAt)
  have hId : project c ∘ lift c = id := funext (project_lift c)
  rw [hId] at h
  have hL := h.unique (hasFDerivAt_id a)
  intro u v huv
  have hEq := congrArg (project c) huv
  change ((project c).comp (fderiv ℝ (lift c) a)) u =
    ((project c).comp (fderiv ℝ (lift c) a)) v at hEq
  simpa only [hL, ContinuousLinearMap.id_apply] using hEq

private theorem lift_range_le {e l : ℕ} (c : AnalyticGraphChart M d k)
    (b : AnalyticGraphChart M e l) (x : M) (hc : x.val ∈ c.ambient) (hb : x.val ∈ b.ambient) :
    LinearMap.range (fderiv ℝ (lift c) (project c x.val)).toLinearMap ≤
      LinearMap.range (fderiv ℝ (lift b) (project b x.val)).toLinearMap := by
  let a := project c x.val
  have ha : a ∈ c.base := c.fst_mem_base hc
  have hbase : lift c a = x.val := lift_project c ⟨x.property, hc⟩
  have hab : ∀ᶠ u in 𝓝 a, u ∈ c.base ∧ lift c u ∈ b.ambient := by
    exact Filter.Eventually.and (c.isOpen_base.mem_nhds ha)
      ((lift_analytic c a ha).continuousAt.preimage_mem_nhds
        (b.isOpen_ambient.mem_nhds (hbase.symm ▸ hb)))
  have hEq : (lift b ∘ project b ∘ lift c) =ᶠ[𝓝 a] lift c := by
    filter_upwards [hab] with u hu
    exact lift_project b ⟨(lift_mem c hu.1).1, hu.2⟩
  have hinner := (project b).hasFDerivAt.comp a
    ((lift_analytic c a ha).differentiableAt.hasFDerivAt)
  have houter : DifferentiableAt ℝ (lift b) ((project b ∘ lift c) a) := by
    change DifferentiableAt ℝ (lift b) (project b (lift c a))
    rw [hbase]
    exact (lift_analytic b _ (b.fst_mem_base hb)).differentiableAt
  have hall := (houter.hasFDerivAt.comp a hinner).congr_of_eventuallyEq hEq.symm
  have hL := hall.unique (lift_analytic c a ha).differentiableAt.hasFDerivAt
  intro w hw
  obtain ⟨v, rfl⟩ := hw
  refine ⟨(project b) (fderiv ℝ (lift c) a v), ?_⟩
  have hEval := congrArg (fun (L : Euclidean d →L[ℝ] Euclidean n) => L v) hL
  change fderiv ℝ (lift b) (project b (lift c a)) ((project b) (fderiv ℝ (lift c) a v)) =
    fderiv ℝ (lift c) a v at hEval
  change fderiv ℝ (lift b) (project b x.val) ((project b) (fderiv ℝ (lift c) a v)) =
    fderiv ℝ (lift c) a v
  rw [← hbase]
  exact hEval

private theorem graphDimension_eq {e l : ℕ} (c : AnalyticGraphChart M d k)
    (b : AnalyticGraphChart M e l) (x : M) (hc : x.val ∈ c.ambient) (hb : x.val ∈ b.ambient) :
    d = e := by
  have h := le_antisymm (lift_range_le c b x hc hb) (lift_range_le b c x hb hc)
  have hf := congrArg (fun V : Submodule ℝ (Euclidean n) => Module.finrank ℝ V) h
  change Module.finrank ℝ (LinearMap.range (fderiv ℝ (lift c) (c.split x.val).1).toLinearMap) =
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (lift b) (b.split x.val).1).toLinearMap) at hf
  rw [LinearMap.finrank_range_of_inj (lift_derivative_injective c (c.fst_mem_base hc)),
    LinearMap.finrank_range_of_inj (lift_derivative_injective b (b.fst_mem_base hb))] at hf
  simpa using hf

theorem analyticParts : analyticPartsType := by
  intro n M hM
  constructor
  · intro x
    obtain ⟨d, k, c, hc⟩ := hM x
    refine ⟨d, ⟨k, c, x.property, hc⟩, ?_⟩
    rintro e ⟨l, b, _, hb⟩
    exact graphDimension_eq b c x hb hc
  · intro d z
    obtain ⟨k, c, _, hc⟩ := z.property
    have hpart : analyticPart M d ∩ c.ambient = M ∩ c.ambient := by
      refine Subset.antisymm ?_ ?_
      · rintro y ⟨⟨_, _, hy, _⟩, hyc⟩
        exact ⟨hy, hyc⟩
      · intro y hy
        exact ⟨⟨k, c, hy⟩, hy.2⟩
    exact ⟨k, ⟨c.split, c.ambient, c.isOpen_ambient, c.base, c.isOpen_base,
      c.height, c.analytic_height, hpart.trans c.eq_graph⟩, hc⟩

open RealAffine
open private evalDerivative evalDerivative_apply eval_hasFDerivAt from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts
open private gradient from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCotangent

private theorem algebraicPart_subset {X : Set (Point n)} :
    algebraicPart X d ⊆ coordinates n ⁻¹' X := by
  rintro z ⟨x, hx, _⟩
  change coordinates n z ∈ X
  rw [hx]
  exact x.property

private theorem graphOnAlgebraicPart {X : Set (Point n)} (hX : isAlgebraic X)
    (hreg : isNonsingular X)
    (c : AnalyticGraphChart (coordinates n ⁻¹' X) d k) :
    algebraicPart X d ∩ c.ambient = (coordinates n ⁻¹' X) ∩ c.ambient := by
  refine le_antisymm (inter_subset_inter_left _ algebraicPart_subset) ?_
  rintro z ⟨hz, hzc⟩
  let y : X := ⟨coordinates n z, hz⟩
  obtain ⟨e, l, he, b, hb⟩ := JointGeometry.RealAffine.regularGraphChart y hX (hreg y)
  have hzb : z ∈ b.ambient := by
    simpa only [y, ContinuousLinearEquiv.symm_apply_apply] using hb
  have hde := graphDimension_eq c b (⟨z, hz⟩ : (coordinates n ⁻¹' X : Set _)) hzc hzb
  exact ⟨⟨y, rfl, hde.symm ▸ he⟩, hzc⟩

private theorem algebraicPart_graphs {X : Set (Point n)}
    (hX : isAlgebraic X) (hreg : isNonsingular X) :
    IsEmbeddedAnalyticManifoldOfDim (algebraicPart X d) d := by
  intro z
  obtain ⟨x, hz, hd⟩ := z.property
  obtain ⟨e, k, he, c, hc⟩ := JointGeometry.RealAffine.regularGraphChart x hX (hreg x)
  have hed : e = d := by exact_mod_cast he.symm.trans hd
  subst e
  refine ⟨k, ⟨c.split, c.ambient, c.isOpen_ambient, c.base, c.isOpen_base,
    c.height, c.analytic_height, (graphOnAlgebraicPart hX hreg c).trans c.eq_graph⟩, ?_⟩
  have hxz : z.val = (coordinates n).symm x.val :=
    (coordinates n).injective (hz.trans ((coordinates n).apply_symm_apply _).symm)
  exact hxz.symm ▸ hc

private theorem algebraicGraph_tangent {X : Set (Point n)} {M : Set (Euclidean n)}
    (hMX : M ⊆ coordinates n ⁻¹' X) (c : AnalyticGraphChart M d k)
    (z : M) (hz : z.val ∈ c.ambient) (x : X) (hcoord : coordinates n z.val = x.val)
    (hd : localDimension (evalPoint x) = (d : WithBot ℕ∞))
    (hreg : isNonsingularAt x) :
    graphTangent c z = SmoothManifolds.EuclideanTubularData.dotOrthogonal
      (jacobianRows (vanishingIdeal X) x.val) := by
  let a := (c.split z.val).1
  let G := fun u => coordinates n (lift c u)
  let J := jacobianRows (vanishingIdeal X) x.val
  have ha : a ∈ c.base := c.fst_mem_base hz
  have hbase : G a = x.val := (congrArg (coordinates n)
    (lift_project c ⟨z.property, hz⟩)).trans hcoord
  have hL := (lift_analytic c a ha).differentiableAt.hasFDerivAt
  have hG : HasFDerivAt G ((coordinates n).toContinuousLinearMap.comp
    (fderiv ℝ (lift c) a)) a := (coordinates n).toContinuousLinearMap.hasFDerivAt.comp a hL
  have hdim : Module.finrank ℝ (graphTangent c z) = d := by
    change Module.finrank ℝ (LinearMap.range (fderiv ℝ G a).toLinearMap) = d
    rw [hG.fderiv, LinearMap.finrank_range_of_inj]
    · simp
    · exact (coordinates n).injective.comp (lift_derivative_injective c ha)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro v ⟨u, rfl⟩
    change ∀ w ∈ J, dotProduct (fderiv ℝ G a u) w = 0
    intro w hw
    refine Submodule.span_induction (p := fun w _ => dotProduct (fderiv ℝ G a u) w = 0)
      ?_ (by simp) (fun w₁ w₂ _ _ h₁ h₂ => by simp [dotProduct_add, h₁, h₂])
      (fun r w _ hw => by simp [dotProduct_smul, hw]) hw
    rintro _ ⟨p, rfl⟩
    let P := fun y : Point n => MvPolynomial.eval y p.val
    have hP : HasFDerivAt P (evalDerivative (gradient x.val p.val)) (G a) :=
      hbase.symm ▸ eval_hasFDerivAt p.val x.val
    have hzero : P ∘ G =ᶠ[𝓝 a] (fun _ => 0) := by
      filter_upwards [c.isOpen_base.mem_nhds ha] with b hb
      have hxb : G b ∈ X := hMX (lift_mem c hb).1
      exact mem_vanishingIdeal.mp p.property _ hxb
    have hPG := (hP.comp a hG.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hzero.symm
    have hEq := congrArg (fun (L : Euclidean d →L[ℝ] ℝ) => L u)
      (hPG.unique (hasFDerivAt_const (x := a) (c := (0 : ℝ))))
    change evalDerivative (gradient x.val p.val) (fderiv ℝ G a u) = 0 at hEq
    rw [evalDerivative_apply] at hEq
    change (∑ i, MvPolynomial.eval x.val (MvPolynomial.pderiv i p.val) *
      fderiv ℝ G a u i) = 0 at hEq
    simpa only [dotProduct, mul_comm] using hEq
  · rw [hdim]
    have hj : (Module.finrank ℝ J : WithBot ℕ∞) + (d : WithBot ℕ∞) = n := by
      change (Module.finrank ℝ J : WithBot ℕ∞) + localDimension (evalPoint x) = n at hreg
      simpa only [hd] using hreg
    have hj' : Module.finrank ℝ J + d = n := by exact_mod_cast hj
    have h := SmoothManifolds.EuclideanTubular.finrank_add_finrank_dotOrthogonal J
    change d = Module.finrank ℝ (SmoothManifolds.EuclideanTubularData.dotOrthogonal J)
    exact Nat.add_left_cancel (hj'.trans h.symm)

theorem algebraicSmooth : algebraicSmoothType := by
  intro n d X hX hreg
  let hM : IsEmbeddedAnalyticManifoldOfDim (algebraicPart X d) d :=
    algebraicPart_graphs hX hreg
  obtain ⟨S, hS, T, hT, hj, htan⟩ := embeddedSmooth hM
  refine ⟨S, hS, T, hT, hj, ?_⟩
  intro z x hx
  obtain ⟨y, hy, hd⟩ := z.property
  have hxy : x = y := Subtype.ext (hx.symm.trans hy)
  subst y
  obtain ⟨k, c, hc⟩ := hM z
  exact (htan c z hc).trans (algebraicGraph_tangent algebraicPart_subset c z hc x hx hd (hreg x))


open private cartesianChart from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01

private theorem cartesian_graphs {m e : ℕ} {N : Set (Euclidean m)}
    (hM : IsEmbeddedAnalyticManifoldOfDim M d) (hN : IsEmbeddedAnalyticManifoldOfDim N e) :
    IsEmbeddedAnalyticManifoldOfDim (cartesian M N) (d + e) := by
  intro z
  let p := (cartesianHomeomorph M N).symm z
  obtain ⟨k, c, hc⟩ := hM p.1
  obtain ⟨l, b, hb⟩ := hN p.2
  exact ⟨k + l, cartesianChart c b, ⟨hc, hb⟩⟩

private theorem product_coordinateComparison {m e : ℕ} {N : Set (Euclidean m)}
    (hM : IsEmbeddedAnalyticManifoldOfDim M d) (hN : IsEmbeddedAnalyticManifoldOfDim N e)
    {S : JointGeometry.Smooth.Manifold d .euclidean M}
    {T : JointGeometry.Smooth.Manifold e .euclidean N}
    (hS : IsGraphSmooth S) (hT : IsGraphSmooth T)
    (C : ProductCoordinates d .euclidean e .euclidean .euclidean)
    (P : JointGeometry.Smooth.Manifold (d + e) .euclidean (M × N))
    (hP : P.smoothStructure.val = maximalExtension ⊤
      (productAtlas C S.smoothStructure.val T.smoothStructure.val))
    (R : JointGeometry.Smooth.Manifold (d + e) .euclidean (cartesian M N))
    (hR : IsGraphSmooth R) (p : M × N) :
    ManifoldSmoothAt P.smoothStructure.val R.smoothStructure.val (cartesianHomeomorph M N) p ∧
    ManifoldSmoothAt R.smoothStructure.val P.smoothStructure.val (cartesianHomeomorph M N).symm
      (cartesianHomeomorph M N p) := by
  let H := cartesianHomeomorph M N
  obtain ⟨k, c, hc⟩ := hM p.1
  obtain ⟨l, b, hb⟩ := hN p.2
  obtain ⟨u, hu, hcu⟩ := hS c ⟨_, c.fst_mem_base hc⟩
  obtain ⟨v, hv, hbv⟩ := hT b ⟨_, b.fst_mem_base hb⟩
  let q := productChart C u v
  have hq : q ∈ P.smoothStructure.val := hP ▸ subset_maximalExtension
    (productAtlas_isContDiffAtlas C ⊤ _ _ S.smoothStructure.property.1
      T.smoothStructure.property.1) ⟨u, hu, v, hv, rfl⟩
  have hqsrc : q.source = u.source ×ˢ v.source :=
    (SmoothManifolds.productChart_source_apply C u v).1
  have hpq : p ∈ q.source := by
    rw [hqsrc]
    exact ⟨hcu.1.symm ▸ hc, hbv.1.symm ▸ hb⟩
  let g := cartesianChart c b
  have hamb (y : M × N) (hy : y ∈ q.source) : (H y).val ∈ g.ambient := by
    rw [hqsrc] at hy
    change (EuclideanSpace.finAddEquivProd ((H y).val)) ∈ c.ambient ×ˢ b.ambient
    rw [show EuclideanSpace.finAddEquivProd ((H y).val) = (y.1.val, y.2.val) from
      ContinuousLinearEquiv.apply_symm_apply _ _]
    obtain ⟨hyu, hyv⟩ := hy
    rw [hcu.1] at hyu
    rw [hbv.1] at hyv
    exact ⟨hyu, hyv⟩
  obtain ⟨w, hw, hgw⟩ := hR g ⟨_, g.fst_mem_base (hamb p hpq)⟩
  have hws (y : M × N) (hy : y ∈ q.source) : H y ∈ w.source :=
    hgw.1.symm ▸ hamb y hy
  let B : RealAffine.Point (d + e) ≃L[ℝ] RealAffine.Point (d + e) :=
    C.linearEquiv.symm.trans
      (((coordinates d).symm.prodCongr (coordinates e).symm).trans
        (EuclideanSpace.finAddEquivProd.symm.trans (coordinates (d + e))))
  have hform (y : M × N) (hy : y ∈ q.source) : (w (H y)).val = B (q y).val := by
    rw [hgw.2.2.1 _ (hws y hy)]
    rw [hqsrc] at hy
    rw [(SmoothManifolds.productChart_source_apply C u v).2 y,
      hcu.2.2.1 y.1 hy.1, hbv.2.2.1 y.2 hy.2]
    change coordinates (d + e)
      (EuclideanSpace.finAddEquivProd.symm
        ((c.split (EuclideanSpace.finAddEquivProd (H y).val).1).1,
         (b.split (EuclideanSpace.finAddEquivProd (H y).val).2).1)) = _
    rw [show EuclideanSpace.finAddEquivProd (H y).val = (y.1.val, y.2.val) from
      ContinuousLinearEquiv.apply_symm_apply _ _]
    simp [B]
  have hforward : ChartContDiffAt ⊤ q w H p := by
    refine extension_of_analyticAt (i := fun y => (q y).val) (B.toContinuousLinearMap.analyticAt _) ?_
    filter_upwards [q.open_source.mem_nhds hpq] with y hy using (hform y hy).symm
  have hback : ChartContDiffAt ⊤ w q H.symm (H p) := by
    refine extension_of_analyticAt (i := fun y => (w y).val)
      (B.symm.toContinuousLinearMap.analyticAt _) ?_
    have hpre : ∀ᶠ y in 𝓝 (H p), H.symm y ∈ q.source :=
      H.symm.continuous.continuousAt.preimage_mem_nhds
        (q.open_source.mem_nhds (by simpa only [Homeomorph.symm_apply_apply] using hpq))
    filter_upwards [hpre] with y hy
    have ht := hform (H.symm y) hy
    change B.symm (w y).val = (q (H.symm y)).val
    rw [H.apply_symm_apply] at ht
    rw [ht, B.symm_apply_apply]
  constructor
  · exact (manifoldContDiffAt_iff_oneChart ⊤ _ _ P.smoothStructure.property.1
      R.smoothStructure.property.1 H p).mpr
      ⟨H.continuous.continuousAt, q, hq, w, hw, hpq, hws p hpq, hforward⟩
  · apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ R.smoothStructure.property.1
      P.smoothStructure.property.1 H.symm (H p)).mpr
    exact ⟨H.symm.continuous.continuousAt, w, hw, q, hq, hws p hpq,
      by simpa only [Homeomorph.symm_apply_apply] using hpq, hback⟩

theorem productSmooth : productSmoothType := by
  intro n m d e M N S T C hS hT hM hN
  obtain ⟨P, _, hP⟩ := exists_product_smoothManifold S T C
  refine ⟨P, hP, ?_, ?_⟩
  · intro k l c b hc hb
    obtain ⟨u, hu, hcu⟩ := hS c hc
    obtain ⟨v, hv, hbv⟩ := hT b hb
    exact ⟨u, v, hcu, hbv, hP ▸ subset_maximalExtension
      (productAtlas_isContDiffAtlas C ⊤ _ _ S.smoothStructure.property.1
        T.smoothStructure.property.1) ⟨u, hu, v, hv, rfl⟩⟩
  · let hMN := cartesian_graphs hM hN
    let R := graphManifold hMN
    have hR : IsGraphSmooth R := graphManifold_hasGraph hMN
    let H := cartesianHomeomorph M N
    have h := product_coordinateComparison hM hN hS hT C P hP R hR
    refine ⟨R, hR, ⟨H.toEquiv, fun p => (h p).1, ?_⟩, rfl⟩
    intro z
    change ManifoldSmoothAt R.smoothStructure.val P.smoothStructure.val
      (cartesianHomeomorph M N).symm z
    simpa only [Homeomorph.apply_symm_apply] using (h ((cartesianHomeomorph M N).symm z)).2

end
end JointGeometry.ChartSmooth
