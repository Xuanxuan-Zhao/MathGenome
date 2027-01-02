import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CurvatureTransport
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0104
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0106
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0107
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0206
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0207
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0301
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MinimizingIndexForm
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Transport

noncomputable section
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.MaximalFlowData SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.LeviCivitaData P202.GeodesicData P202.ExponentialData
open P202.ConvexNormalData P202.CompletenessData P202.CompleteExponentialData
open Set Filter
open scoped Topology
namespace IndexGeometry.GEO12.Support.Geodesics
open Atlas Transport
set_option maxHeartbeats 1600000

theorem realization : Specs.IndexGeometry.GEO12.Geodesics.realization := by
  intro M g
  obtain ⟨T,hT,_⟩ := canonical_representative g
  have hm := pairing_eq g
  have hc := isLeviCivita g
  exact ⟨metric g, connection g, T, hm, hc, hT,
    fun _ ho _ hy _ hx => nabla_eq g _ _ hm hc ho hy hx, RAt_eq g _ _ hm hc T hT⟩

theorem parallel : Specs.IndexGeometry.GEO12.Geodesics.parallel :=
  ⟨Geo0701.C0104.parallel_exists_unique, Geo0701.C0104.transport_linear,
   Geo0702.parallelTransportAt_smooth, Geo0702.exists_smooth_parallelFrame⟩

theorem flow : Specs.IndexGeometry.GEO12.Geodesics.flow :=
  ⟨Geo0701.C0105.family_exists, Geo0701.C0105.maximal_unique,
   Geo0701.C0105.domain_open_smooth, Geo0701.C0105.affine_geodesic,
   Geo0701.C0105.constant_speed, Geo0701.C0106.smooth,
   Geo0701.C0106.radial_identity, Geo0701.C0106.derivative_zero,
   Geo0701.C0106.normal_chart_exists, Geo0701.C0106.normal_chart_identities,
   Geo0701.C0107.gauss_normal, Geo0701.C0106.differential_eq_gauss,
   Geo0701.C0206.radialJacobiField⟩

theorem variation : Specs.IndexGeometry.GEO12.Geodesics.variation :=
  ⟨Geo0701.C0207.smooth, Geo0701.C0207.fixed_endpoint_boundary,
   Geo0701.C0207.piecewise, P202.Geometry.MinimizingIndexForm.indexForm_nonneg⟩

theorem uniformRadius : Specs.IndexGeometry.GEO12.Geodesics.uniformRadius := by
  intro n X t hc S g C F _ hF
  choose r V h hr ho hp _ hs he hf hi hd _ _ using
    P202.Geometry.ConvexNormalNeighborhoods.uniform_inverse S g C F hF
  obtain ⟨s, hcov⟩ := isCompact_univ.elim_finite_subcover V ho
    (fun x _ => mem_iUnion.mpr ⟨x, hp x⟩)
  obtain ⟨δ, hδ, hle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, δ ≤ r x := by
    classical
    by_cases hn : s.Nonempty
    · obtain ⟨x,hx,hmin⟩ := s.exists_min_image r hn
      exact ⟨r x, hr x, hmin⟩
    · exact ⟨1, one_pos, fun x hx => (hn ⟨x,hx⟩).elim⟩
  refine ⟨δ,hδ,fun p => ?_⟩
  obtain ⟨x,hx,hpx⟩ := mem_iUnion₂.mp (hcov (mem_univ p))
  exact ⟨h x, hs x, he x, hf x, hi x, fun v hv => hd x p hpx v (hv.trans (hle x hx))⟩

theorem complete : Specs.IndexGeometry.GEO12.Geodesics.complete := by
  intro n X t hc S g C hC
  have H := P202.Geometry.HopfRinow.hopf_rinow S g C hC
  constructor
  · intro h
    exact H.2.1.mpr fun _ _ hK _ => hK.isCompact
  intro h
  refine ⟨fun p r => ?_, H.2.2.1 h⟩
  have cont : Continuous (lengthDistance g p) :=
    (P202.Geometry.CompleteExponentialMinimizers.lengthDistance_continuous g).comp
      (continuous_const.prodMk continuous_id)
  have cl : IsClosed {q | lengthDistance g p q ≤ r} := isClosed_le cont continuous_const
  have sub : closure {q | lengthDistance g p q < r} ⊆ {q | lengthDistance g p q ≤ r} :=
    closure_minimal (fun q hq => (show lengthDistance g p q < r from hq).le) cl
  have proper := H.2.1.mp h p
  exact ⟨proper _ cl ⟨r,fun _ hq => hq⟩, proper _ isClosed_closure ⟨r,fun _ hq => sub hq⟩⟩

open SmoothManifolds.SectionExtension
open P202.Geometry.ConnectionForms (section_ext section_add_apply mulSection_apply)
open SmoothManifolds (scalarContDiffAt_iff)
open scoped Manifold
set_option backward.isDefEq.respectTransparency false

theorem bundleConnection : Specs.IndexGeometry.GEO12.Geodesics.bundleConnection := by
  intro M B D
  obtain ⟨V,grp,modV,top,G,e,hb,he⟩ := AtlasComparison.realization M B
  let := grp
  let := modV
  let := top
  let pull (s : Section G) := fun y => (e y).symm (s.val y)
  have hs (s : Section G) : B.SectionOn univ (pull s) := by
    apply (AtlasComparison.sections M B univ isOpen_univ _).mpr
    intro a i x hx
    have hx' : x ∈ G.baseSet a := by rw [hb]; exact hx.2
    have hv := coordinates_smoothAt G (s := s.val) a hx' (s.property x)
    apply (scalarContDiffAt_iff _ _ _ _).mpr
    apply (hv.postcomp (ContinuousLinearMap.proj i : Euclidean B.rank →L[ℝ] ℝ).contDiff).congr
    filter_upwards [(B.opened a).mem_nhds hx.2] with y hy
    have hh := he a y hy (pull s y)
    unfold pull at hh
    rw [LinearEquiv.apply_symm_apply] at hh
    exact congrFun hh i
  have push (s : ∀ x, B.fiber x) (h : B.SectionOn univ s) :
      SmoothManifolds.SectionExtensionData.SmoothSection G (fun x => e x (s x)) := by
    intro x
    have hx : x ∈ G.baseSet x := by rw [hb]; exact B.covers x
    apply smoothAt_of_coordinates G (s := fun y => e y (s y)) x hx
    apply SmoothManifolds.FrameData.VectorSmoothAt.pi
    intro i
    have h' := (AtlasComparison.sections M B univ isOpen_univ _).mp h x i x
      ⟨mem_univ x, B.covers x⟩
    have hv : SmoothManifolds.FrameData.VectorSmoothAt M.presentation.smoothStructure.val
        (fun y => B.coord x y (s y) i) x := (scalarContDiffAt_iff _ _ _ _).mp h'
    apply hv.congr
    filter_upwards [(B.opened x).mem_nhds (B.covers x)] with y hy
    exact congrFun (he x y hy (s y)).symm i
  let cov (X : Field M.presentation) (s : Section G) : Section G :=
    ⟨_,push _ (D.smooth univ isOpen_univ (pull s) (liftField X) (hs s) (lift_smooth X))⟩
  have eval (X : Field M.presentation) (s : Section G) (x : M) :
      (cov X s).val x = e x (D.D (pull s) x (liftField X x)) := rfl
  have prod (X : Field M.presentation) (f : Global M) (s : Section G) :
      cov X (mulSection f s) = mulSection (act M.presentation X f) s + mulSection f (cov X s) := by
    apply section_ext
    intro x
    have eq : pull (mulSection f s) = fun y => f.val y • pull s y :=
      funext fun y => map_smul (e y).symm _ _
    rw [eval, eq, section_add_apply, mulSection_apply, mulSection_apply, eval, act_eq]
    have key := D.leibniz univ isOpen_univ f.val (pull s) (global_smooth f) (hs s) x
      (mem_univ x) (liftField X x)
    rw [key, map_add, map_smul, map_smul]
    unfold pull
    rw [LinearEquiv.apply_symm_apply]
    rfl
  let L (X : Field M.presentation) : Section G →ₗ[ℝ] Section G :=
    { toFun := cov X
      map_add' := by
        intro s t
        apply section_ext
        intro x
        have eq : pull (s + t) = fun y => pull s y + pull t y :=
          funext fun y => map_add (e y).symm _ _
        rw [eval, eq, D.add univ isOpen_univ _ _ (hs s) (hs t) x (mem_univ x),
          section_add_apply, eval, eval, LinearMap.add_apply]
        exact map_add (e x) _ _
      map_smul' := by
        intro c s
        apply section_ext
        intro x
        have eq : pull (c • s) = fun y => c • pull s y :=
          funext fun y => map_smul (e y).symm _ _
        change (cov X (c • s)).val x = c • (cov X s).val x
        rw [eval, eq, eval, D.leibniz univ isOpen_univ (fun _ => c) _ contMDiffOn_const
          (hs s) x (mem_univ x) (liftField X x)]
        simp [mfderiv_const] }
  let A : Field M.presentation →ₗ[ℝ] Section G →ₗ[ℝ] Section G :=
    { toFun := L
      map_add' := by
        intro X Y
        apply LinearMap.ext
        intro s
        apply section_ext
        intro x
        change (cov (X + Y) s).val x = (cov X s).val x + (cov Y s).val x
        have eq : liftField (X + Y) x = liftField X x + liftField Y x :=
          map_add (tangentEquiv M x).symm _ _
        rw [eval, eval, eval, eq, map_add]
        exact map_add (e x) _ _
      map_smul' := by
        intro c X
        apply LinearMap.ext
        intro s
        apply section_ext
        intro x
        change (cov (c • X) s).val x = c • (cov X s).val x
        have eq : liftField (c • X) x = c • liftField X x :=
          map_smul (tangentEquiv M x).symm _ _
        rw [eval, eval, eq, map_smul]
        exact map_smul (e x) _ _ }
  have lin (f : Global M) (X : Field M.presentation) (s : Section G) :
      A (mulSection f X) s = mulSection f (A X s) := by
    apply section_ext
    intro x
    change (cov (mulSection f X) s).val x = f.val x • (cov X s).val x
    have eq : liftField (mulSection f X) x = f.val x • liftField X x :=
      map_smul (tangentEquiv M x).symm _ _
    rw [eval, eval, eq, map_smul]
    exact map_smul (e x) _ _
  exact ⟨V,grp,modV,top,G,e,⟨A,lin,prod⟩,hb,he,eval⟩

theorem boundaryless : Specs.IndexGeometry.GEO12.Geodesics.boundaryless := by
  intro M g hb
  have h0 : SmoothManifolds.intrinsicBoundary M.presentation = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have face := (SmoothManifolds.intrinsicBoundary_iff_chart M.presentation (chart M x)
      (M.compatible (chart_mem_atlas _ x)) x (mem_chart_source _ x)).mp hx
    have hi : extChartAt M.model x x ∈ interior (range M.model) :=
      (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
        (show x ∉ M.model.boundary M by simp [hb])
    rw [AtlasComparison.extValue] at hi
    have hs : range M.model ⊆ modelSet M.dim M.kind := by
      rintro _ ⟨z,rfl⟩
      rw [M.inclusion]
      exact z.property
    exact (SmoothManifolds.mem_modelFace_iff_not_mem_interior (chart M x x)).mp face
      (interior_mono hs hi)
  obtain ⟨S,hto,hfrom⟩ :=
    SmoothManifolds.exists_boundaryless_euclidean_smoothManifold M.presentation h0
  let f : Diffeomorph S.smoothStructure.val M.presentation.smoothStructure.val :=
    ⟨Equiv.refl M,hfrom,hto⟩
  choose e he using SmoothManifolds.differential_diffeomorph S M.presentation f
  let i : P202.MetricData.SmoothImmersion S M.presentation id :=
    ⟨hfrom,fun x => (e x).toLinearMap,he,fun x => (e x).injective⟩
  obtain ⟨m,hm⟩ := P202.Geometry.SmoothMetrics.pullback_metric S M.presentation id i (metric g)
  obtain ⟨C,hC,_⟩ := Geo0701.C0103.exists_unique m
  obtain ⟨T,hT,_⟩ := Geo0701.C0201.curvature_and_commutators.2.1 C
  obtain ⟨F,hF⟩ := Geo0701.C0105.family_exists S C
  exact ⟨S,m,C,T,F,e,hto,hfrom,he,hm,hC,hT,hF⟩

end IndexGeometry.GEO12.Support.Geodesics
