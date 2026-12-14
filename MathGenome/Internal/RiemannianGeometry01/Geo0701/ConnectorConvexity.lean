import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ConnectorConvexity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.HadamardConnectors
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0207
import Mathlib.Analysis.Calculus.Deriv.Shift

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.ConnectorConvexity

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
  SmoothManifolds.ProductData SmoothManifolds.ModelData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData P202.CurveData
  P202.FirstVariationData P202.SecondVariationData P202.CurveConnectionData
  P202.ConvexNormalData P202.NonpositiveJacobiData
open P202.Geometry
open Specs.Geo0701.HadamardConnectors Specs.Geo0701.ConnectorConvexity
open Set Filter
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem distance_smooth (g : RiemannianMetric S)
    (C : Connection (tangentBundle S))
    {F : CurveFamily (Phase S)} {L : M × M → Phase S} (hL : HasConnectors g C F L)
    {q r : ℝ → Phase S} (hq : IsGeodesicOn S C univ q) (hr : IsGeodesicOn S C univ r) :
    ContDiff ℝ (⊤ : ℕ∞) (halfSquaredDistance g q r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have hq' := GeodesicCriticalityCorners.geodesic_position_smoothCurveOn C
    D13Unified.OpenTimeInterval.whole q hq (J := univ) (subset_univ _)
  have hr' := GeodesicCriticalityCorners.geodesic_position_smoothCurveOn C
    D13Unified.OpenTimeInterval.whole r hr (J := univ) (subset_univ _)
  let z : ℝ → M × M := fun s => ((q s).1, (r s).1)
  have hz : ContinuousAt z t :=
    ((hq'.1 t (mem_univ t)).continuousAt (by simp)).prodMk
      ((hr'.1 t (mem_univ t)).continuousAt (by simp))
  obtain ⟨c, hc, hct, X, hX, hXt, hXeq⟩ := hq'.2 t (mem_univ t)
  obtain ⟨d, hd, hdt, Y, hY, hYt, hYeq⟩ := hr'.2 t (mem_univ t)
  let P := (tangentStructure S).productCoordinates
  have hchart : productChart P c d ∈ endpointAtlas S := ⟨c, hc, d, hd, rfl⟩
  have hprod := SmoothManifolds.productChart_source_apply P c d
  have hzsource : z t ∈ (productChart P c d).source := by
    rw [hprod.1]
    exact ⟨hct, hdt⟩
  obtain ⟨W, hW, hzW, H, hH, heq⟩ := (hL.smoothSquaredDistance (z t)).2 _ hchart hzsource
  let k : ℝ → Euclidean (n + n) := fun s => P.linearEquiv (X s, Y s)
  have hk : ContDiffAt ℝ (⊤ : ℕ∞) k t :=
    (P.linearEquiv.toContinuousLinearMap.contDiff.contDiffAt).comp t (hX.prodMk hY)
  have hkt : k t ∈ W := by
    simpa only [hprod.2, k, hXt, hYt, z] using hzW
  have hrep : (fun s => H (k s)) =ᶠ[𝓝 t] fun s => squaredDistance S g (z s) := by
    rw [nhdsWithin_univ] at hXeq hYeq
    filter_upwards [hXeq, hYeq, heq.comp_tendsto hz] with s hs hr hs'
    change (c (q s).1).val = X s at hs
    change (d (r s).1).val = Y s at hr
    simpa only [Function.comp_apply, hprod.2, k, ← hs, ← hr, z] using hs'
  exact (((hH.contDiffAt (hW.mem_nhds hkt)).comp t hk).congr_of_eventuallyEq hrep.symm).div_const 2

private theorem endpoint_trace_data (C : Connection (tangentBundle S))
    {q : ℝ → Phase S} (hq : IsGeodesicOn S C univ q) (t : ℝ)
    {A : ℝ × ℝ → M} {s : ℝ} (htrace : (fun a => A (a, s)) = fun a => (q (a + t)).1) :
    variationAcceleration C A s = 0 ∧ q t = (⟨A (0,s), variationField S A s⟩ : Phase S) := by
  let p := affineCurve S q 1 t
  have hp : IsGeodesicOn S C univ p :=
    GeodesicIVP.affine_geodesic S C univ q 1 t hq
  have hpos : (fun a => A (a, s)) = fun a => (p a).1 := by
    simpa only [p, affineCurve, one_mul] using htrace
  have hv a : velocity S (fun a => (p a).1) a = (p a).2 :=
    PiecewiseCurves.velocity_eq (CurveCovariantDerivative.ordinary_velocity_iff.mp (hp a (mem_univ _)).1)
  have hzero : p 0 = q t := by simp [p, affineCurve]
  constructor
  · change covariantDerivative C (fun a => A (a,s)) (velocity S (fun a => A (a,s))) 0 = 0
    refine Eq.mpr (congrArg (fun c : ℝ → M =>
      covariantDerivative C c (velocity S c) 0 = (0 : TangentSpace S (c 0))) hpos) ?_
    rw [funext hv]
    exact CurveCovariantDerivative.covariantDerivativeWithin_eq C (mem_univ 0)
      uniqueDiffWithinAt_univ (hp 0 (mem_univ 0)).2
  · change q t = ⟨A (0,s), velocity S (fun a => A (a,s)) 0⟩
    rw [← hzero]
    have he := congrArg (fun f : ℝ → M => (⟨f 0, velocity S f 0⟩ : Phase S)) hpos
    rw [hv] at he
    exact he.symm

private theorem variation_index (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    {F : CurveFamily (Phase S)} {L : M × M → Phase S} (hL : HasConnectors g C F L)
    {q r : ℝ → Phase S} (hq : IsGeodesicOn S C univ q) (hr : IsGeodesicOn S C univ r)
    (t : ℝ) :
    let A := connectorVariation F L q r t
    let V := variationField S A
    HasDerivAt (deriv (halfSquaredDistance g q r))
      (indexForm g C R (fun s => A (0,s)) 0 1 V V) t := by
  let A := connectorVariation F L q r t
  let f := halfSquaredDistance g q r
  have hA : SmoothVariationOn S A 1 0 1 := hL.variation q r hq hr t 1
  have hσ : (fun s => A (0,s)) = connector F L (q t).1 (r t).1 := by
    simp [A, connectorVariation]
  have hgeo : IsAffineGeodesicSegment C (fun s => A (0,s)) 0 1 :=
    hσ.symm ▸ hL.affine (q t).1 (r t).1
  have htrace₀ : (fun a => A (a,0)) = fun a => (q (a+t)).1 := by
    funext a
    simpa only [A, connectorVariation, add_comm a t] using (hL.endpoints (q (t+a)).1 (r (t+a)).1).1
  have htrace₁ : (fun a => A (a,1)) = fun a => (r (a+t)).1 := by
    funext a
    simpa only [A, connectorVariation, add_comm a t] using (hL.endpoints (q (t+a)).1 (r (t+a)).1).2
  have hboundary : accelerationBoundary g C A 0 1 = 0 := by
    simp [accelerationBoundary, (endpoint_trace_data C hq t htrace₀).1,
      (endpoint_trace_data C hr t htrace₁).1, pairing]
  have hE : variedEnergy g A 0 1 = fun a => f (t+a) := by
    funext a
    exact hL.energy (q (t+a)).1 (r (t+a)).1
  have hd := C0207.smooth g C hC R hR A 1 0 1 zero_lt_one zero_le_one hA hgeo
  rw [hE, hboundary, add_zero] at hd
  have htranslate : deriv (fun a => f (t+a)) = fun a => deriv f (t+a) :=
    funext (deriv_comp_const_add f t)
  rw [htranslate] at hd
  have hd' : HasDerivAt (fun a => deriv f (t+a))
      (indexForm g C R (fun s => A (0,s)) 0 1 (variationField S A) (variationField S A))
      (t-t) := by
    simpa only [sub_self] using hd
  have heq : (fun a => deriv f (t + (a-t))) = deriv f := by
    funext a
    exact congrArg (deriv f) (by ring)
  have h := hd'.comp_sub_const t t
  change HasDerivAt (fun a => deriv f (t + (a-t))) _ t at h
  rw [heq] at h
  exact h

private theorem index_nonneg (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R) (hK : NonpositiveSectionalCurvature g R)
    (σ : ℝ → M) (V : (s : ℝ) → TangentSpace S (σ s)) (s : ℝ) :
    0 ≤ indexIntegrand g C R σ 0 1 V V s := by
  let T := segmentTangent S σ 0 1 s
  let D := covariantDerivativeWithin C σ V (Icc 0 1) s
  exact sub_nonneg.mpr ((NonpositiveJacobiGrowth.curvature_nonpos g C hC R hR hK
    (σ s) (V s) T).trans (SmoothMetrics.pairing_self_nonneg g (σ s) D))

private theorem dependent_eq_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v w : E} (hw : w ≠ 0) (h : ¬ LinearIndependent ℝ ![v, w]) :
    ∃ c : ℝ, v = c • w := by
  have h' : ¬ LinearIndependent ℝ ![w, v] :=
    fun hi => h (LinearIndependent.pair_symm_iff.mp hi)
  rw [LinearIndependent.pair_iff' hw] at h'
  push Not at h'
  obtain ⟨c, hc⟩ := h'
  exact ⟨c, hc.symm⟩

private theorem index_zero_fields (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (hK : StrictlyNegativeSectionalCurvature g R)
    {A : ℝ × ℝ → M} (hA : SmoothVariationOn S A 1 0 1)
    (hT : ∀ s ∈ Icc (0 : ℝ) 1, segmentTangent S (fun s => A (0,s)) 0 1 s ≠ 0)
    (hzero : indexForm g C R (fun s => A (0,s)) 0 1 (variationField S A) (variationField S A) = 0) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      HasCovariantDerivativeWithinAt C (fun s => A (0,s)) (variationField S A) (Icc 0 1) s 0 ∧
        ∃ c : ℝ, variationField S A s = c • segmentTangent S (fun s => A (0,s)) 0 1 s := by
  let σ := fun s => A (0,s)
  let V := variationField S A
  let j := indexIntegrand g C R σ 0 1 V V
  have hKn : NonpositiveSectionalCurvature g R := fun p x y h => (hK p x y h).le
  have hjn : ∀ s, 0 ≤ j s := index_nonneg g C hC R hR hKn σ V
  have hσc := FirstVariation.variation_continuousOn_slice hA (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
  have hσ := FirstVariation.variation_coordinateC1On_slice hA (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
  have hV := FirstVariation.variationField_c1 hA zero_lt_one
  have hjc : ContinuousOn j (Icc 0 1) :=
    SecondVariation.indexIntegrand_continuousOn g C R zero_lt_one hσ hσc
      (fun s hs => FirstVariation.segmentVelocity_spec hA zero_lt_one hs)
      (FirstVariation.segmentVelocity_c1 hA zero_lt_one zero_lt_one) hV hV
  intro s hs
  have hjzero : j s = 0 := by
    by_contra hne
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const hjc (fun x _ => hjn x)
      ⟨s, hs, lt_of_le_of_ne (hjn s) (Ne.symm hne)⟩
    change (∫ x in (0:ℝ)..1, (0:ℝ)) < indexForm g C R σ 0 1 V V at hlt
    have hzero' : indexForm g C R σ 0 1 V V = 0 := hzero
    rw [intervalIntegral.integral_zero, hzero'] at hlt
    exact (lt_irrefl _ hlt)
  let T := segmentTangent S σ 0 1 s
  let D := covariantDerivativeWithin C σ V (Icc 0 1) s
  change pairing g (σ s) D D - curvatureForm g R (σ s) (V s) T T (V s) = 0 at hjzero
  have hc := NonpositiveJacobiGrowth.curvature_nonpos g C hC R hR hKn (σ s) (V s) T
  have hp := SmoothMetrics.pairing_self_nonneg g (σ s) D
  have hD : D = 0 := by
    by_contra hne
    have hpos : 0 < pairing g (σ s) D D := g.positive (σ s) D hne
    linarith
  have hdep : ¬ LinearIndependent ℝ ![V s, T] := by
    intro hi
    have hg := SectionalRecovery.gram_pos (pairing g (σ s)) (g.symmetric (σ s))
      (g.positive (σ s)) (V s) T hi
    have hlt : curvatureForm g R (σ s) (V s) T T (V s) < 0 := by
      simpa only [zero_mul] using (div_lt_iff₀ hg).mp (hK (σ s) (V s) T hi)
    linarith
  refine ⟨?_, ?_⟩
  · have hder := (CurveCovariantDerivative.segment_derivative C zero_lt_one hσ hσc hV hs).1
    exact hD ▸ hder
  · change ∃ c : ℝ, V s = c • T
    have hTs : T ≠ 0 := hT s hs
    exact dependent_eq_smul (E := TangentSpace S (σ s)) (v := V s) (w := T) hTs hdep

private theorem connector_tangent_ne_zero [ConnectedSpace M]
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (hc : LengthMetricComplete g)
    {F : CurveFamily (Phase S)} (hF : IsMaximalFamily S C F)
    {L : M × M → Phase S} (hL : HasConnectors g C F L)
    (x y : M) (hpos : 0 < lengthDistance g x y ^ 2 / 2) :
    ∀ s ∈ Icc (0 : ℝ) 1, segmentTangent S (connector F L x y) 0 1 s ≠ 0 := by
  let w := L (x,y)
  let p := F.curve w
  let σ := connector F L x y
  have hw := hF w
  have hwhole := (C0301.hopfRinow S g C hC).1.mp hc w _ _ hw
  have ht (a : ℝ) : a ∈ (F.interval w).carrier := hwhole.symm ▸ mem_univ a
  have hv (a : ℝ) : HasVelocityAt S σ a (p a).2 :=
    CurveCovariantDerivative.ordinary_velocity_iff.mp (hw.2.2.1 a (ht a)).1
  intro s hs hs0
  have hT : segmentTangent S σ 0 1 s = (p s).2 := by
    apply CurveCovariantDerivative.velocity_unique hs (uniqueDiffOn_Icc zero_lt_one s hs)
    · exact FirstVariation.segmentVelocity_spec (hL.affine x y).1 zero_lt_one hs
    · obtain ⟨hcont, e, he, hes, hd⟩ := hv s
      exact ⟨hcont.continuousWithinAt, e, he, hes, hd.hasDerivWithinAt⟩
  have hps : (p s).2 = 0 := hT.symm.trans hs0
  have hspeed (a : ℝ) : speed g σ a = 0 := by
    change tangentNorm g (p a).1 (velocity S σ a) = 0
    rw [PiecewiseCurves.velocity_eq (hv a),
      GeodesicIVP.constant_speed S g C hC (F.interval w) p hw.2.2.1 a (ht a) s (ht s),
      hps, SmoothMetrics.tangentNorm_zero]
  have hE := hL.energy x y
  change (1/2 : ℝ) * (∫ a in (0:ℝ)..1, speed g σ a ^ 2) = _ at hE
  simp only [hspeed, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, mul_zero] at hE
  exact (ne_of_gt hpos) hE.symm

theorem convexity : convexityType.{u} := by
  intro n M _ _ _ S g C hC R hR hK hc F hF
  have hKn : NonpositiveSectionalCurvature g R := fun p x y h => (hK p x y h).le
  obtain ⟨L, hL⟩ := HadamardConnectors.connectors S g C hC R hR hKn hc F hF
  refine ⟨L, hL, ?_⟩
  intro q r hq hr
  let f := halfSquaredDistance g q r
  have hf := distance_smooth g C hL hq.1 hr.1
  have hd := variation_index g C hC R hR hL hq.1 hr.1
  refine ⟨hf, ?_, ?_⟩
  · apply convexOn_of_deriv2_nonneg convex_univ hf.continuous.continuousOn
      (hf.differentiable (by simp)).differentiableOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t _
    change 0 ≤ deriv (deriv f) t
    rw [(hd t).deriv]
    exact intervalIntegral.integral_nonneg_of_forall zero_le_one
      (index_nonneg g C hC R hR hKn _ _)
  · intro t
    refine ⟨hd t, ?_⟩
    intro hzero hpos
    let A := connectorVariation F L q r t
    have hA : SmoothVariationOn S A 1 0 1 := hL.variation q r hq.1 hr.1 t 1
    have hσ : (fun s => A (0,s)) = connector F L (q t).1 (r t).1 := by
      simp [A, connectorVariation]
    have hT := hσ.symm ▸ connector_tangent_ne_zero g C hC hc hF hL (q t).1 (r t).1 hpos
    have hfield := index_zero_fields g C hC R hR hK hA hT ((hd t).deriv.symm.trans hzero)
    refine ⟨hfield, ?_, ?_⟩
    · have htrace : (fun a => A (a,0)) = fun a => (q (a+t)).1 := by
        funext a
        simpa only [A, connectorVariation, add_comm a t] using (hL.endpoints (q (t+a)).1 (r (t+a)).1).1
      obtain ⟨c, hc⟩ := (hfield 0 (by simp)).2
      exact ⟨c, (endpoint_trace_data C hq.1 t htrace).2.trans
        (congrArg (fun v => (⟨A (0,0), v⟩ : Phase S)) hc)⟩
    · have htrace : (fun a => A (a,1)) = fun a => (r (a+t)).1 := by
        funext a
        simpa only [A, connectorVariation, add_comm a t] using (hL.endpoints (q (t+a)).1 (r (t+a)).1).2
      obtain ⟨c, hc⟩ := (hfield 1 (by simp)).2
      exact ⟨c, (endpoint_trace_data C hr.1 t htrace).2.trans
        (congrArg (fun v => (⟨A (0,1), v⟩ : Phase S)) hc)⟩

end Geo0701.ConnectorConvexity
