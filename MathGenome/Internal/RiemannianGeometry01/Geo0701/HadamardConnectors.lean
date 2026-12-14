import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.HadamardConnectors
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0301
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0411
import MathGenome.Internal.RiemannianGeometry01.Geo0701.GeodesicSegments
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods

import MathGenome.Internal.RiemannianGeometry01.Geo0701.EndpointInverse
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Geo0701.HadamardConnectors

open Specs.Geo0701.HadamardConnectors
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.MaximalFlowData
  SmoothManifolds.ModelData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.CurvatureData P202.NonpositiveJacobiData P202.CompletenessData
  P202.ExponentialData P202.ConvexNormalData P202.CompleteExponentialData
  P202.FirstVariationData P202.SecondVariationData P202.CurveData
open P202.Geometry
open Set Filter
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem fiber_bijective [ConnectedSpace M] [SimplyConnectedSpace M]
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (hK : NonpositiveSectionalCurvature g R) (hc : LengthMetricComplete g)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F) (p : M) :
    Function.Bijective (fiberExponential F p) := by
  obtain ⟨A⟩ := ExponentialPullbackComplete.affine_model_exists S p
  let _ := A.topology
  obtain ⟨D, hD⟩ := (C0411.simply_connected S g C hC R hR hK hc F hF p).1 A
  rw [← funext hD]
  exact D.toEquiv.bijective

private theorem norm_eq_distance [ConnectedSpace M]
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (hc : LengthMetricComplete g) (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (hinj : Function.Injective (fiberExponential F p)) (v : TangentSpace S p) :
    tangentNorm g p v = lengthDistance g p (fiberExponential F p v) := by
  obtain ⟨w, hw, hnorm⟩ := C0301.minimizingInitialVectorExists g C hC hc F hF p
    (fiberExponential F p v)
  rwa [hinj hw] at hnorm

private theorem endpoint_bijective (F : CurveFamily (Phase S))
    (h : ∀ p, Function.Bijective (fiberExponential F p)) :
    Function.Bijective (endpointMap S F) := by
  constructor
  · rintro ⟨p, v⟩ ⟨q, w⟩ hvw
    have hpq : p = q := congrArg Prod.fst hvw
    subst q
    have hEq : v = w := (h p).1 (congrArg Prod.snd hvw)
    rw [hEq]
  · rintro ⟨p, q⟩
    obtain ⟨v, hv⟩ := (h p).2 q
    exact ⟨⟨p, v⟩, Prod.ext rfl hv⟩

/-- Compose the connector's ambient chart germs with the two geodesic traces. -/
private theorem smooth_connector_variation (C : Connection (tangentBundle S))
    (σ : M → M → ℝ → M) (hσ : ∀ z, SegmentSmoothAt S σ z)
    (q r : ℝ → Phase S) (hq : IsGeodesicOn S C univ q) (hr : IsGeodesicOn S C univ r)
    (s₀ ε : ℝ) :
    SmoothVariationOn S (fun z => σ (q (s₀ + z.1)).1 (r (s₀ + z.1)).1 z.2) ε 0 1 := by
  have hq' := GeodesicCriticalityCorners.geodesic_position_smoothCurveOn C
    D13Unified.OpenTimeInterval.whole q hq (J := univ) (subset_univ _)
  have hr' := GeodesicCriticalityCorners.geodesic_position_smoothCurveOn C
    D13Unified.OpenTimeInterval.whole r hr (J := univ) (subset_univ _)
  let time : ℝ × ℝ → ℝ := fun z => s₀ + z.1
  let k : ℝ × ℝ → ℝ × (M × M) := fun z => (z.2, (q (time z)).1, (r (time z)).1)
  have ht : Continuous time := continuous_const.add continuous_fst
  have hk (z : ℝ × ℝ) : ContinuousAt k z :=
    continuousAt_snd.prodMk
      (((hq'.1 (time z) (mem_univ _)).continuousAt (by simp)).comp ht.continuousAt |>.prodMk
        (((hr'.1 (time z) (mem_univ _)).continuousAt (by simp)).comp ht.continuousAt))
  refine ⟨fun z _ => ((hσ (k z)).1.comp (hk z)).continuousWithinAt, ?_⟩
  intro z _
  obtain ⟨e, he, hqe, X, hX, hXval, hXeq⟩ := hq'.2 (time z) (mem_univ _)
  obtain ⟨d, hd, hrd, Y, hY, hYval, hYeq⟩ := hr'.2 (time z) (mem_univ _)
  obtain ⟨c, hc, hcz⟩ := S.smoothStructure.property.1.1 (σ (k z).2.1 (k z).2.2 (k z).1)
  obtain ⟨W, hW, hzW, H, hH, hHeq⟩ := (hσ (k z)).2 e he d hd c hc hqe hrd hcz
  let j : ℝ × ℝ → ℝ × (Euclidean n × Euclidean n) :=
    fun w => (w.2, X (time w), Y (time w))
  have ht' : ContDiffAt ℝ (⊤ : ℕ∞) time z := contDiffAt_const.add contDiffAt_fst
  have hj : ContDiffAt ℝ (⊤ : ℕ∞) j z :=
    contDiffAt_snd.prodMk ((hX.comp z ht').prodMk (hY.comp z ht'))
  have hjW : j z ∈ W := by
    change (z.2, X (time z), Y (time z)) ∈ W
    rw [hXval, hYval]
    exact hzW
  have heq : (fun w => H (j w)) =ᶠ[𝓝 z]
      (fun w => (c (σ (k w).2.1 (k w).2.2 (k w).1)).val) := by
    rw [nhdsWithin_univ] at hXeq hYeq
    filter_upwards [hXeq.comp_tendsto ht.continuousAt, hYeq.comp_tendsto ht.continuousAt,
      hHeq.comp_tendsto (hk z)] with w hXw hYw hHw
    change H (w.2, X (time w), Y (time w)) = _
    change (e (q (time w)).1).val = X (time w) at hXw
    change (d (r (time w)).1).val = Y (time w) at hYw
    rw [← hXw, ← hYw]
    exact hHw
  exact ⟨c, hc, hcz, H ∘ j, (hH.contDiffAt (hW.mem_nhds hjW)).comp z hj,
    heq.eq_of_nhds, heq.symm.filter_mono nhdsWithin_le_nhds⟩

theorem connectors_conditional
    (localInverse : Specs.Geo0701.EndpointInverse.localInverse.{u}) : connectorsType.{u} := by
  classical
  intro n M _ _ _ S g C hC R hR hK hc F hF
  have hbij p := fiber_bijective g C hC R hR hK hc F hF p
  have hE := endpoint_bijective F hbij
  let L : M × M → Phase S := (Equiv.ofBijective (endpointMap S F) hE).symm
  have hright : Function.RightInverse L (endpointMap S F) :=
    (Equiv.ofBijective (endpointMap S F) hE).right_inv
  have hleft : Function.LeftInverse L (endpointMap S F) :=
    (Equiv.ofBijective (endpointMap S F) hE).left_inv
  have hcomplete := (C0301.hopfRinow S g C hC).1.mp hc
  have hwhole (w : Phase S) : (F.interval w).carrier = univ :=
    hcomplete w _ _ (hF w)
  have htime (w : Phase S) (t : ℝ) : t ∈ (F.interval w).carrier := by
    rw [hwhole]
    exact mem_univ t
  have hnorm (x y : M) :
      tangentNorm g (L (x, y)).1 (L (x, y)).2 = lengthDistance g x y := by
    have hx : (L (x, y)).1 = x := congrArg Prod.fst (hright (x, y))
    have hy : fiberExponential F (L (x, y)).1 (L (x, y)).2 = y :=
      congrArg Prod.snd (hright (x, y))
    have h := norm_eq_distance g C hC hc F hF (L (x, y)).1
      (hbij _).1 (L (x, y)).2
    rw [hy] at h
    exact h.trans (congrArg (fun a => lengthDistance g a y) hx)
  have hLog (xy : M × M) :
      ManifoldSmoothAt (endpointAtlas S) (phaseManifold S).smoothStructure.val L xy := by
    let w := L xy
    have hregular := NonpositiveJacobiGrowth.nonsingular_on_domain S g C hC R hR hK
      F hF w.1 w.2 (htime w 1)
    obtain ⟨h, hw, hInv⟩ := localInverse S g C F hC hF w (htime w 1) hregular
    have hxy : xy ∈ h.target := by
      rw [← hright xy, ← hInv.2.1 hw]
      exact h.map_source hw
    apply SmoothManifolds.manifoldContDiffAt_congr (hInv.2.2.2.1 xy hxy)
    filter_upwards [h.open_target.mem_nhds hxy] with z hz
    apply hE.1
    exact ((hInv.2.1 (h.map_target hz)).symm.trans (h.right_inv hz)).trans (hright z).symm
  have hsmooth (z) : SegmentSmoothAt S (connector F L) z :=
    ConvexNormalNeighborhoods.segment_smooth_of_log C F hF L z (hLog z.2) (htime _ _)
  have hend (x y : M) : connector F L x y 0 = x ∧ connector F L x y 1 = y := by
    constructor
    · rw [connector, (hF _).2.1]
      exact congrArg Prod.fst (hright (x, y))
    · exact congrArg Prod.snd (hright (x, y))
  refine ⟨L, ⟨hright, hleft, hLog, ?_, hend, ?_, hsmooth, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y t
    exact (ExponentialNormalCoordinates.radial_identity S C F hF _ _ t (htime _ _)).2.symm
  · intro x t
    have hzero : endpointMap S F (⟨x, 0⟩ : Phase S) = (x, x) :=
      Prod.ext rfl (ExponentialNormalCoordinates.zero_section S C F hF x).2
    have hL := (congrArg L hzero).symm.trans (hleft ⟨x, 0⟩)
    have he := (hF ⟨x, 0⟩).2.2.2 D13Unified.OpenTimeInterval.whole
      (constantCurve S x) (mem_univ _) rfl (C0105.zero_maximal S C x).2.2.1
    rw [connector, hL, he.2 (mem_univ t)]
    rfl
  · intro x y
    exact CutCriterion.affine_segment_of_geodesic C (F.interval (L (x, y))) _
      (hF _).2.2.1 zero_lt_one (fun t _ => htime _ t)
  · intro x y
    let w := L (x, y)
    have hx : w.1 = x := congrArg Prod.fst (hright (x, y))
    have hy : fiberExponential F w.1 w.2 = y := congrArg Prod.snd (hright (x, y))
    obtain ⟨γ, h0, h1, htrace, _, hgeo, hlength⟩ :=
      CompleteExponentialMinimizers.radial_segment g C hC F hF w.1
        (fun v => htime ⟨w.1, v⟩ 1) w.2
    exact ⟨γ, htrace, h0.trans hx, h1.trans hy, ⟨F.curve w, hgeo, htrace⟩,
      hlength.trans (hnorm x y)⟩
  · intro x y γ hγ hx hy t ht
    obtain ⟨I, q, hI, hq, hphase⟩ := (GeodesicSegments.affine_iff_extension C γ zero_lt_one).mp hγ
    have hbase (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (q s).1 = γ s :=
      congrArg Sigma.fst (hphase hs)
    have huniq := (C0411.simply_connected S g C hC R hR hK hc F hF x).2.2
      y 0 1 0 1 zero_lt_one zero_lt_one I (F.interval (L (x, y))) q (F.curve (L (x, y)))
      hI (fun s _ => htime _ s) hq (hF _).2.2.1
      ((hbase 0 (by simp)).trans hx) (hend x y).1
      ((hbase 1 (by simp)).trans hy) (hend x y).2 t ht
    simpa only [sub_zero, one_mul, add_zero, hbase t ht, connector] using huniq
  · intro x y
    let w := L (x, y)
    have hspeed (t : ℝ) : speed g (connector F L x y) t = lengthDistance g x y := by
      have hv := (hF w).2.2.1 t (htime w t)
      change tangentNorm g (F.curve w t).1 (velocity S (fun r => (F.curve w r).1) t) = _
      rw [PiecewiseCurves.velocity_eq (CurveCovariantDerivative.ordinary_velocity_iff.mp hv.1)]
      rw [C0105.constant_speed S g C hC (F.interval w) _ (hF w).2.2.1
        t (htime w t) 0 (htime w 0), (hF w).2.1]
      exact hnorm x y
    unfold variedEnergy
    simp_rw [hspeed, intervalIntegral.integral_const, sub_zero, one_smul]
    ring
  · rintro ⟨x, y⟩
    apply ConvexNormalNeighborhoods.squaredDistance_smooth_of_log g L (x, y) (hLog (x, y))
    apply Eventually.of_forall
    rintro ⟨a, b⟩
    change lengthDistance g a b ^ 2 = _
    rw [← hnorm a b, SmoothMetrics.tangentNorm_sq]
  · exact smooth_connector_variation C (connector F L) hsmooth

theorem unit_geodesic_is_line_conditional : unitGeodesicIsLineType.{u} := by
  intro n M _ _ _ S g C hC R hR hK hc q hq hunit
  obtain ⟨F, hF⟩ := C0105.family_exists S C
  refine ⟨hq, hunit, ?_⟩
  intro s t
  let w : Phase S := ⟨(q s).1, (t - s) • (q s).2⟩
  let r := affineCurve S q (t - s) s
  have hr : IsGeodesicOn S C univ r := by
    exact C0105.affine_geodesic S C univ q (t - s) s hq
  have h0 : r 0 = w := by
    have htime : (t - s) * 0 + s = s := by rw [mul_zero, zero_add]
    exact congrArg (fun z : Phase S => (⟨z.1, (t - s) • z.2⟩ : Phase S))
      (congrArg q htime)
  have he := (hF w).2.2.2 D13Unified.OpenTimeInterval.whole r (mem_univ _) h0 hr
  have h1 : (F.curve w 1).1 = (q t).1 := by
    rw [he.2 (mem_univ (1 : ℝ))]
    change (q ((t - s) * 1 + s)).1 = _
    rw [mul_one, sub_add_cancel]
  have hn := norm_eq_distance g C hC hc F hF (q s).1
    (fiber_bijective g C hC R hR hK hc F hF (q s).1).1 ((t - s) • (q s).2)
  change tangentNorm g (q s).1 ((t - s) • (q s).2) = lengthDistance g (q s).1 (F.curve w 1).1 at hn
  rw [SmoothMetrics.tangentNorm_smul, hunit s, mul_one, h1] at hn
  exact hn.symm

end Geo0701.HadamardConnectors

universe v8_closure_6942e3adb43325aa_u0
theorem _root_.«Geo0701».«HadamardConnectors».«connectors» : _root_.«Specs».«Geo0701».«HadamardConnectors».«connectorsType».{v8_closure_6942e3adb43325aa_u0} :=
  @_root_.«Geo0701».«HadamardConnectors».«connectors_conditional».{v8_closure_6942e3adb43325aa_u0} (@_root_.«Geo0701».«EndpointInverse».«local_inverse».{v8_closure_6942e3adb43325aa_u0})
theorem _root_.«Geo0701».«HadamardConnectors».«unit_geodesic_is_line» : _root_.«Specs».«Geo0701».«HadamardConnectors».«unitGeodesicIsLineType».{v8_closure_6942e3adb43325aa_u0} :=
  @_root_.«Geo0701».«HadamardConnectors».«unit_geodesic_is_line_conditional».{v8_closure_6942e3adb43325aa_u0}
