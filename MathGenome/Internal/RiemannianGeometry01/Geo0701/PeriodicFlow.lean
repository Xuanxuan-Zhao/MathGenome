import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PeriodicFlow
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0301
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ClosedGeodesics
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteExponentialMinimizers

set_option autoImplicit false

namespace Geo0701.PeriodicFlow

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.LeviCivitaData
  P202.CriticalityData P202.CurveData
open P202.Geometry
open Set
open scoped ENNReal

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem phase_eq_position_velocity (C : Connection (tangentBundle S))
    (q : ℝ → Phase S) (hq : IsGeodesicOn S C univ q) (t : ℝ) :
    (⟨(q t).1, velocity S (fun r => (q r).1) t⟩ : Phase S) = q t := by
  obtain ⟨hc, e, he, hp, hd⟩ := (hq t (mem_univ t)).1
  have hv : HasVelocityAt S (fun r => (q r).1) t (q t).2 :=
    ⟨hc.continuousAt Filter.univ_mem, e, he, hp, hasDerivWithinAt_univ.mp hd⟩
  rw [PiecewiseCurves.velocity_eq hv]

private theorem phase_eq_of_position_eq (C : Connection (tangentBundle S))
    (q r : ℝ → Phase S) (hq : IsGeodesicOn S C univ q)
    (hr : IsGeodesicOn S C univ r)
    (h : (fun t => (q t).1) = fun t => (r t).1) : q = r := by
  funext t
  calc
    q t = ⟨(q t).1, velocity S (fun s => (q s).1) t⟩ :=
      (phase_eq_position_velocity C q hq t).symm
    _ = ⟨(r t).1, velocity S (fun s => (r s).1) t⟩ :=
      congrArg (fun c : ℝ → M => (⟨c t, velocity S c t⟩ : Phase S)) h
    _ = r t := phase_eq_position_velocity C r hr t

private theorem eq_of_initial_phase (C : Connection (tangentBundle S))
    (q r : ℝ → Phase S) (hq : IsGeodesicOn S C univ q)
    (hr : IsGeodesicOn S C univ r) (h : q 0 = r 0) : q = r := by
  obtain ⟨I, c, hc⟩ := C0105.maximal_exists S C (q 0)
  have hqc := (hc.2.2.2 D13Unified.OpenTimeInterval.whole q (mem_univ _) rfl hq).2
  have hrc := (hc.2.2.2 D13Unified.OpenTimeInterval.whole r (mem_univ _) h.symm hr).2
  funext t
  exact (hqc (mem_univ t)).symm.trans (hrc (mem_univ t))

private theorem affine_univ (C : Connection (tangentBundle S)) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C univ q) (a b : ℝ) :
    IsGeodesicOn S C univ (affineCurve S q a b) := by
  exact C0105.affine_geodesic S C univ q a b hq

theorem periodic_iff_return : Specs.PeriodicFlow.periodic_iff_returnType.{u} := by
  intro n M _ S C q P hq
  have hshift (t : ℝ) : affineCurve S q 1 P t = q (t + P) := by
    simp [affineCurve]
  have hs : IsGeodesicOn S C univ (fun t => q (t + P)) := by
    rw [← funext hshift]
    exact affine_univ C q hq 1 P
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h t
    exact congrFun
      (phase_eq_of_position_eq C (fun t => q (t + P)) q hs hq (funext h)) t
  · intro h t
    exact congrArg (fun w : Phase S => w.1) (h t)
  · intro h
    simpa only [zero_add] using h 0
  · intro h t
    exact congrFun (eq_of_initial_phase C (fun t => q (t + P)) q hs hq
      (by simpa only [zero_add] using h)) t

theorem smooth : Specs.PeriodicFlow.smoothType.{u} := by
  intro n M _ S C q hq
  exact ⟨GeodesicCriticalityCorners.geodesic_position_smoothCurveOn C
      D13Unified.OpenTimeInterval.whole q hq (subset_univ _),
    GeodesicCriticalityCorners.geodesic_velocity_smoothFieldAlongOn C
      D13Unified.OpenTimeInterval.whole q hq (subset_univ _)⟩

private theorem speed_eq_initial (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (q : ℝ → Phase S) (hq : IsGeodesicOn S C univ q) (t : ℝ) :
    tangentNorm g (q t).1 (q t).2 = tangentNorm g (q 0).1 (q 0).2 :=
  C0105.constant_speed S g C hC D13Unified.OpenTimeInterval.whole q hq
    t (mem_univ _) 0 (mem_univ _)

theorem speed_pos : Specs.PeriodicFlow.speed_posType.{u} := by
  intro n M _ S g C hC q hq hn
  refine ⟨lt_of_le_of_ne (MetricFoundation.tangentNorm_nonneg g _ _) ?_,
    speed_eq_initial g C hC q hq⟩
  intro h
  have hv := (MetricFoundation.tangentNorm_eq_zero_iff g (q 0).1 (q 0).2).mp h.symm
  have hi : q 0 = constantCurve S (q 0).1 0 := by
    change q 0 = ⟨(q 0).1, 0⟩
    rw [← hv]
  have he := eq_of_initial_phase C q (constantCurve S (q 0).1) hq
    (C0105.zero_maximal S C (q 0).1).2.2.1 hi
  obtain ⟨s,t,hst⟩ := hn
  apply hst
  rw [he]
  rfl

private theorem nonconstant_of_unit_speed (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C univ q) (h1 : tangentNorm g (q 0).1 (q 0).2 = 1) :
    ∃ s t : ℝ, (q s).1 ≠ (q t).1 := by
  by_contra hn
  have hpos : (fun t => (q t).1) = fun t => (constantCurve S (q 0).1 t).1 := by
    funext t
    by_contra ht
    exact hn ⟨t, 0, ht⟩
  have he := phase_eq_of_position_eq C q (constantCurve S (q 0).1) hq
    (C0105.zero_maximal S C (q 0).1).2.2.1 hpos
  have hnorm := congrArg (fun w : Phase S => tangentNorm g w.1 w.2) (congrFun he 0)
  change tangentNorm g (q 0).1 (q 0).2 = tangentNorm g (q 0).1 0 at hnorm
  rw [h1, MetricFoundation.tangentNorm_zero] at hnorm
  exact one_ne_zero hnorm

theorem length_eq_speed_mul : Specs.PeriodicFlow.length_eq_speed_mulType.{u} := by
  intro n M _ S g C hC q hq P hP
  dsimp only
  constructor
  · change (∫ t in (0 : ℝ)..P, tangentNorm g (q t).1 (q t).2) = _
    simp only [speed_eq_initial g C hC q hq, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_comm]
  · let I := D13Unified.OpenTimeInterval.whole
    have hdom : Icc 0 P ⊆ I.carrier := subset_univ _
    let c := CompleteExponentialMinimizers.geodesicRepresentative C I q hq hP.le hdom
    have hc : EqOn c (fun t => (q t).1) (Icc 0 P) := fun _ _ => rfl
    refine ⟨c, hc, ?_⟩
    change (∫ t in (0 : ℝ)..P, speed g c t) = _
    simpa only [sub_zero] using
      GeodesicCriticalityCorners.geodesic_piece_length_of_eqOn g C hC I q hq hP hdom c hc

theorem unit_reparametrization : Specs.PeriodicFlow.unit_reparametrizationType.{u} := by
  intro n M _ S g C hC P q hc
  obtain ⟨hP, hq, hp, hn⟩ := hc
  let a := tangentNorm g (q 0).1 (q 0).2
  change ClosedGeodesics.isUnitClosedGeodesic g C (a * P) (affineCurve S q a⁻¹ 0) ∧
    ClosedGeodesics.closedGeodesicLength g P q = a * P
  have ha : 0 < a := (speed_pos g C hC q hq hn).1
  have ha' : a ≠ 0 := ne_of_gt ha
  let r := affineCurve S q a⁻¹ 0
  have hr : IsGeodesicOn S C univ r := affine_univ C q hq _ _
  have hper : Function.Periodic (fun t => (r t).1) (a * P) := by
    intro t
    have ht : a⁻¹ * (t + a * P) + 0 = (a⁻¹ * t + 0) + P := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ha']
      simp
    change (q (a⁻¹ * (t + a * P) + 0)).1 = (q (a⁻¹ * t + 0)).1
    rw [ht, hp (a⁻¹ * t + 0)]
  have hunit (t : ℝ) : tangentNorm g (r t).1 (r t).2 = 1 := by
    change tangentNorm g (q (a⁻¹ * t + 0)).1 (a⁻¹ • (q (a⁻¹ * t + 0)).2) = 1
    rw [MetricFoundation.tangentNorm_smul, abs_of_pos (inv_pos.mpr ha),
      speed_eq_initial g C hC q hq]
    exact inv_mul_cancel₀ ha'
  exact ⟨⟨⟨mul_pos ha hP, hr, (periodic_iff_return C r (a * P) hr).1.mp hper,
    nonconstant_of_unit_speed g C r hr (hunit 0)⟩, hunit⟩,
    (length_eq_speed_mul g C hC q hq P hP).1⟩

theorem lengths_eq_unit_periods : Specs.PeriodicFlow.lengths_eq_unit_periodsType.{u} := by
  intro n M _ S g C hC
  ext L
  constructor
  · rintro ⟨P, q, hc, hL⟩
    obtain ⟨hu, hlen⟩ := unit_reparametrization g C hC P q hc
    exact ⟨_, _, hu, hlen ▸ hL⟩
  · rintro ⟨P, q, hu, hL⟩
    refine ⟨P, q, hu.1, ?_⟩
    have hlen := (length_eq_speed_mul g C hC q hu.1.2.1 P hu.1.1).1
    rw [hlen, hu.2 0, one_mul]
    exact hL

theorem unit_period_iff_flow_return : Specs.PeriodicFlow.unit_period_iff_flow_returnType.{u} := by
  intro n M _ _ S g C hC hcomplete F hF P
  have htime (w : Phase S) : (F.interval w).carrier = univ :=
    (C0301.hopfRinow S g C hC).1.mp hcomplete w (F.interval w) (F.curve w) (hF w)
  have hgeo (w : Phase S) : IsGeodesicOn S C univ (F.curve w) := by
    rw [← htime w]
    exact (hF w).2.2.1
  constructor
  · rintro ⟨q, ⟨hP, hq, hp, _⟩, hu⟩
    refine ⟨hP, q 0, hu 0, ?_⟩
    have he := eq_of_initial_phase C (F.curve (q 0)) q (hgeo (q 0)) hq (hF (q 0)).2.1
    rw [he]
    exact (periodic_iff_return C q P hq).2.mp hp
  · rintro ⟨hP, w, hu, hret⟩
    have hu0 : tangentNorm g (F.curve w 0).1 (F.curve w 0).2 = 1 := by
      rw [(hF w).2.1]
      exact hu
    have hper : Function.Periodic (F.curve w) P :=
      (periodic_iff_return C (F.curve w) P (hgeo w)).2.mpr (hret.trans (hF w).2.1.symm)
    refine ⟨F.curve w, ⟨hP, hgeo w, hper,
      nonconstant_of_unit_speed g C (F.curve w) (hgeo w) hu0⟩, ?_⟩
    intro t
    exact (speed_eq_initial g C hC (F.curve w) (hgeo w) t).trans hu0

end Geo0701.PeriodicFlow
