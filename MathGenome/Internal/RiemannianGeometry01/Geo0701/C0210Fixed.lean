import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0210Fixed
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CutPolarDomain
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CurvatureAlgebra

set_option autoImplicit false

namespace Geo0701.C0210Fixed
open Set
open scoped ENNReal
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.CurveData P202.ConnectionData P202.LeviCivitaData
  P202.GeodesicData P202.CurvatureData P202.ExponentialData P202.ExponentialJacobiData
  P202.CompletenessData P202.CompleteExponentialData P202.CutTimeData
  P202.CutCriterionData P202.CutPolarData P202.MinimizingIndexData
open P202.Geometry
open Specs.Geo0701.C0210Fixed

universe u

theorem complete_geometry : complete_geometryType.{u} := by
  intro n M _ _ S g hc
  obtain ⟨C, F, hC, hF, hfull⟩ := CutTime.complete_exponential_exists S g hc
  obtain ⟨R, hR, _⟩ := CurvatureAlgebra.tensor_exists_unique C
  exact ⟨C, R, F, hC, hR, hF, hfull⟩

theorem minimizing_interval : minimizing_intervalType.{u} :=
  CutTime.cut_time_interval

theorem finite_cut : finite_cutType.{u} :=
  CutCriterion.finite_cut_criterion

theorem interior : interiorType.{u} :=
  CutCriterion.interior_unique_nonconjugate

theorem minimizing_stability : minimizing_stabilityType.{u} :=
  CutCriterion.minimizing_stability

theorem cut_time_continuous : cut_time_continuousType.{u} :=
  CutPolarDomain.cut_polar.2.2.1

theorem polar_diffeomorphism : polar_diffeomorphismType.{u} :=
  CutPolarDomain.cut_polar.2.2.2.1

theorem distance_regular : distance_regularType.{u} :=
  CutPolarDomain.cut_polar.2.2.2.2

theorem polar_radius : polar_radiusType.{u} := by
  intro n M _ _ S g hn hc C hC R hR F hF p tv htv
  have hm := (minimizing_interval S g hn hc C hC F hF p tv.2).2.2.2.1 tv.1
  exact ⟨CutPolarDomain.interior_nonsingular g hn hc C hC R hR F hF p tv.2 htv.1 htv.2,
    (hm.mpr ⟨htv.1.le, htv.2.le⟩).2⟩

theorem affine_segment : affine_segmentType.{u} := by
  intro n M _ _ S g hc C hC F hF p w I α γ hdom hinit hα htrace
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨hsub, hmatch⟩ := (hF ⟨p, w⟩).2.2.2 I α (hdom hzero) hinit hα
  have hrad : EqOn γ (fun s => fiberExponential F p (s • w)) (Icc 0 1) := by
    intro s hs
    calc
      γ s = (α s).1 := htrace hs
      _ = (F.curve ⟨p, w⟩ s).1 := congrArg Sigma.fst (hmatch (hdom hs)).symm
      _ = fiberExponential F p (s • w) :=
        (ExponentialNormalCoordinates.radial_identity_at C F hF p w s (hsub (hdom hs))).2.symm
  have hstart : γ 0 = p := (htrace hzero).trans (congrArg Sigma.fst hinit)
  have hend : fiberExponential F p w = γ 1 := by
    simpa only [one_smul] using (hrad hone).symm
  have hlen : length g γ = tangentNorm g p w := by
    have h := GeodesicCriticalityCorners.geodesic_piece_length_of_eqOn g C hC I α hα
      (a := 0) (b := 1) (by norm_num) hdom γ htrace
    change length g γ = _ at h
    have hspeed := congrArg (fun z : Phase S => tangentNorm g z.1 z.2) hinit
    rw [hspeed, sub_zero, mul_one] at h
    exact h
  refine ⟨hrad, hstart, hend, hlen, ?_⟩
  constructor
  · intro hmin
    obtain ⟨z, hz⟩ := CutCriterion.minimizing_initial_vector_exists g C hC hc F hF p (γ 1)
    have hfull := HopfRinow.full_exponential_of_geodesicallyComplete C
      ((HopfRinow.hopf_rinow S g C hC).1.mp hc) F hF p
    obtain ⟨η, hη0, hη1, _, _, _, hηlen⟩ :=
      CompleteExponentialMinimizers.radial_segment g C hC F hF p hfull z
    have hle := hmin η (hη0.trans hstart.symm) (hη1.trans hz.1)
    rw [hlen, hηlen, hz.2] at hle
    have hge := CompleteExponentialMinimizers.lengthDistance_le_length g γ
    rw [hstart, hlen] at hge
    exact ⟨hend, le_antisymm hle hge⟩
  · intro hw a b η hη0 hη1
    have hle := CompleteExponentialMinimizers.lengthDistance_le_length g η
    rw [hη0, hη1, hstart] at hle
    rwa [hlen, hw.2]

private theorem radial_trace_injective
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (hfull : FullExponentialAt F p) :
    Function.Injective (fun (w : TangentSpace S p) (t : Icc (0 : ℝ) 1) =>
      fiberExponential F p (t.val • w)) := by
  intro v w heq
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  let E := (tangentStructure S).fiberCoordinates.equiv e he p hp
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hder (z : TangentSpace S p) :
      HasDerivWithinAt (fun t => (e (F.curve ⟨p, z⟩ t).1).val)
        (E z) (Icc 0 1) 0 := by
    have hinit := (hF ⟨p, z⟩).2.1
    have hv := (hF ⟨p, z⟩).2.2.1 0 (hF ⟨p, z⟩).1 |>.1
    have hp' : (F.curve ⟨p, z⟩ 0).1 ∈ e.source := by rw [hinit]; exact hp
    have h := CurveCovariantDerivative.velocity_coordinates
      (ParallelTransport.hasVelocityWithinAt_mono hv (subset_univ (Icc 0 1)))
      hzero e he hp'
    convert h using 1
    generalize F.curve ⟨p, z⟩ 0 = a at hinit hp' ⊢
    subst a
    rfl
  have htrace : EqOn (fun t => (e (F.curve ⟨p, v⟩ t).1).val)
      (fun t => (e (F.curve ⟨p, w⟩ t).1).val) (Icc (0 : ℝ) 1) := by
    intro t ht
    have hpos (z : TangentSpace S p) :
        fiberExponential F p (t • z) = (F.curve ⟨p,z⟩ t).1 :=
      (ExponentialNormalCoordinates.radial_identity_at C F hF p z t
        (by rw [CompleteExponentialMinimizers.full_interval C F hF p hfull z]; trivial)).2
    exact congrArg (fun x : M => (e x).val)
      ((hpos v).symm.trans ((congrFun heq ⟨t, ht⟩).trans (hpos w)))
  apply E.injective
  exact (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 hzero).eq_deriv _
    ((hder v).congr (fun _ ht => (htrace ht).symm) (htrace hzero).symm) (hder w)

theorem minimizing_segments : minimizing_segmentsType.{u} := by
  intro n M _ _ S g hc C hC F hF p q
  have hfull := HopfRinow.full_exponential_of_geodesicallyComplete C
    ((HopfRinow.hopf_rinow S g C hC).1.mp hc) F hF p
  have hinj := radial_trace_injective S C F hF p hfull
  refine ⟨hinj, ?_, hinj.injOn, ?_⟩
  · intro w hw
    obtain ⟨γ, h0, h1, hrad, hmin⟩ :=
      CutCriterion.minimizing_initial_vector_segment g C hC F hF p hfull q w hw
    have hdom : Icc (0 : ℝ) 1 ⊆ (F.interval ⟨p,w⟩).carrier := by
      rw [CompleteExponentialMinimizers.full_interval C F hF p hfull w]
      exact subset_univ _
    refine ⟨F.interval ⟨p,w⟩, F.curve ⟨p,w⟩, γ,
      hdom, (hF ⟨p,w⟩).2.2.1, ?_, h0, h1, hmin, fun t => (hrad t.property).symm⟩
    intro t ht
    exact (hrad ht).trans (ExponentialNormalCoordinates.radial_identity_at C F hF p w t (hdom ht)).2
  · rintro f ⟨I, α, γ, hdom, hα, htrace, h0, h1, hmin, hf⟩
    have hbase : (α 0).1 = p := (htrace (by norm_num)).symm.trans h0
    rcases hphase : α 0 with ⟨x, z⟩
    rw [hphase] at hbase
    change x = p at hbase
    subst x
    obtain ⟨hrad, _, _, _, hw⟩ := affine_segment S g hc C hC F hF p z I α γ hdom hphase hα htrace
    refine ⟨z, ?_, funext fun t => (hrad t.property).symm.trans (hf t).symm⟩
    change MinimizingInitialVector g F p q z
    rw [← h1]
    exact hw.mp hmin

end Geo0701.C0210Fixed
