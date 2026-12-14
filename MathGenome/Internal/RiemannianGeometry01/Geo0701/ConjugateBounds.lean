import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ConjugateBounds
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ConjugateRadius
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0206
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0301
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RegularExp
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SmoothMetrics
import Mathlib.Basic.ENNReal.Real

set_option autoImplicit false

namespace Geo0701.ConjugateBounds

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
open P202.GeodesicData P202.CompletenessData P202.ExponentialData P202.ExponentialJacobiData
open P202.Geometry.SmoothMetrics
open Specs.Geo0701.ConjugateBounds

universe u

private theorem interval_eq_univ {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ConnectedSpace M] {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} (hC : IsLeviCivita g C)
    (hc : LengthMetricComplete g) {F : CurveFamily (Phase S)} (hF : IsMaximalFamily S C F)
    (w : Phase S) : (F.interval w).carrier = Set.univ :=
  (C0301.hopfRinow S g C hC).1.mp hc w (F.interval w) (F.curve w) (hF w)

private theorem mem_exponential_domain {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ConnectedSpace M] {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} (hC : IsLeviCivita g C)
    (hc : LengthMetricComplete g) {F : CurveFamily (Phase S)} (hF : IsMaximalFamily S C F)
    (w : Phase S) : w ∈ exponentialDomain F := by
  change (1 : ℝ) ∈ (F.interval w).carrier
  rw [interval_eq_univ hC hc hF w]
  exact Set.mem_univ _

theorem unit_geodesic_from_time : unitGeodesicFromTime.{u} := by
  intro n M _ _ _ S g C hC hc F hF I q hq a ha _
  let w := q a
  have hAll := interval_eq_univ hC hc hF w
  refine ⟨hAll, ?_⟩
  let r := affineCurve S (F.curve w) 1 (-a)
  have hr : IsGeodesicOn S C D13Unified.OpenTimeInterval.whole.carrier r :=
    fun t ht =>
      P202.Geometry.GeodesicIVP.affine_geodesic S C (F.interval w).carrier (F.curve w)
        1 (-a) (hF w).2.2.1 t (by
          change 1 * t + -a ∈ (F.interval w).carrier
          rw [hAll]
          exact Set.mem_univ _)
  have hInit : q a = r a := by
    simpa [r, affineCurve] using (hF w).2.1.symm
  have hEq := P202.Geometry.GeodesicIVP.overlap_unique S C
    I D13Unified.OpenTimeInterval.whole q r hq hr a ⟨ha, Set.mem_univ _⟩ hInit
  intro t ht
  simpa [r, affineCurve, sub_eq_add_neg] using (hEq ⟨ht, Set.mem_univ _⟩).symm

theorem conjugate_time_iff_singular : conjugateTimeIffSingular.{u} := by
  intro n M _ _ _ S g C hC hc R hR F hF t ht
  change ENNReal.ofReal t ∈ conjugateTimes S g C hC R hR F hF ↔ _
  constructor
  · rintro ⟨p, v, s, hv, hs, htime, hconj, heq⟩
    have hts := (ENNReal.ofReal_eq_ofReal_iff ht.le hs.le).mp heq
    subst s
    refine ⟨p, t • v, ?_, mem_exponential_domain hC hc hF ⟨p, t • v⟩,
      (C0206.conjugacyIffSingular S g C hC R hR F hF p v t ht htime).mp hconj⟩
    rw [tangentNorm_smul, abs_of_pos ht, hv, mul_one]
  · rintro ⟨p, v, hv, _, hsing⟩
    let e : TangentSpace S p := t⁻¹ • v
    have he : tangentNorm g p e = 1 := by
      dsimp [e]
      rw [tangentNorm_smul, abs_of_pos (inv_pos.mpr ht), hv, inv_mul_cancel₀ ht.ne']
    have hscale : t • e = v := by
      dsimp [e]
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have htime : t ∈ (F.interval ⟨p, e⟩).carrier := by
      rw [interval_eq_univ hC hc hF ⟨p, e⟩]
      exact Set.mem_univ _
    refine ⟨p, e, t, he, ht, htime, ?_, rfl⟩
    apply (C0206.conjugacyIffSingular S g C hC R hR F hF p e t ht htime).mpr
    rwa [hscale]

theorem nonsingular_of_lt_conj : nonsingularOfLtConj.{u} := by
  intro n M _ _ hn S g C hC hc R hR F hF p v hlt
  have hdom := mem_exponential_domain hC hc hF ⟨p, v⟩
  refine ⟨hdom, ?_⟩
  by_cases hv : v = 0
  · subst v
    let E := castTangent S (C0106.zero_section S C F hF p).2
    have hId : ∀ w, E (fiberDifferential S F p 0 w) = w :=
      C0106.fiber_differential_zero S C F hF p (C0106.zero_section S C F hF p).2
    exact ⟨fun x y h => (hId x).symm.trans ((congrArg E h).trans (hId y)),
      fun y => ⟨E y, E.injective (hId (E y))⟩⟩
  · by_contra hsing
    have hpos : 0 < tangentNorm g p v :=
      lt_of_le_of_ne (tangentNorm_nonneg g p v)
        (Ne.symm (mt (tangentNorm_eq_zero_iff g p v).mp hv))
    have htime := (conjugate_time_iff_singular hn S g C hC hc R hR F hF
      (tangentNorm g p v) hpos).mpr ⟨p, v, rfl, hdom, hsing⟩
    exact (not_lt_of_ge (sInf_le htime)) hlt

theorem inj_le_conj : injLeConj.{u} := by
  intro n M _ _ hn S g C hC hc R hR F hF
  change (⨅ p, Geo0701Specs.InjectivityRadius.injAtValue g F p) ≤
    sInf (conjugateTimes S g C hC R hR F hF)
  apply le_sInf
  intro r hr
  obtain ⟨p, v, t, hv, ht, htime, hconj, rfl⟩ := hr
  have hsing := (C0206.conjugacyIffSingular S g C hC R hR F hF p v t ht htime).mp hconj
  have hnorm : tangentNorm g p (t • v) = t := by
    rw [tangentNorm_smul, abs_of_pos ht, hv, mul_one]
  refine (iInf_le _ p).trans ?_
  apply sSup_le
  rintro s ⟨radius, ⟨hpos, hball⟩, rfl⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra! hlt
  have hregular := (RegularExp.diffeo_ball_iff S g C F hC hF p radius hpos).mp hball
  exact hsing (hregular.2.2 (t • v) (hnorm.trans_lt hlt))

end Geo0701.ConjugateBounds
