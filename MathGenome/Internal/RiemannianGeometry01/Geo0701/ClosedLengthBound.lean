import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ClosedLengthBound
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0106
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PeriodicFlow
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RegularExp
import Mathlib.Basic.ENNReal.Inv

set_option autoImplicit false

namespace Geo0701.ClosedLengthBound

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.ExponentialData
open Geo0701Specs.InjectivityRadius (injValue injAtValue DiffeoBallValue)
open P202.Geometry
open scoped ENNReal

universe u

private theorem inj_le_half_unit_period
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (P : ℝ) (q : ℝ → Phase S)
    (hq : ClosedGeodesics.isUnitClosedGeodesic g C P q) :
    injValue g F ≤ ENNReal.ofReal (P / 2) := by
  obtain ⟨⟨hP, hgeo, hperiodic, _⟩, hunit⟩ := hq
  let p := (q 0).1
  let v : TangentSpace S p := (q 0).2
  let t : ℝ := P / 2
  have ht : 0 < t := half_pos hP
  have hv : tangentNorm g p v = 1 := hunit 0
  have hv_ne : v ≠ 0 := by
    intro h
    rw [h, MetricFoundation.tangentNorm_zero] at hv
    exact zero_ne_one hv
  have hnorm : tangentNorm g p (t • v) = t := by
    rw [MetricFoundation.tangentNorm_smul, abs_of_pos ht, hv, mul_one]
  have hnorm_neg : tangentNorm g p ((-t) • v) = t := by
    rw [MetricFoundation.tangentNorm_smul, abs_neg, abs_of_pos ht, hv, mul_one]
  have hdistinct : t • v ≠ (-t) • v := by
    intro h
    have hinj : Function.Injective (fun a : ℝ => a • v) :=
      smul_left_injective ℝ (M := TangentSpace S p) hv_ne
    have heq : t = -t := hinj h
    linarith
  -- The all-time closed geodesic agrees with the maximal family at its initial phase.
  have hmax := (hF (q 0)).2.2.2 D13Unified.OpenTimeInterval.whole q
    (Set.mem_univ 0) rfl hgeo
  have hexp (s : ℝ) : fiberExponential F p (s • v) = (q s).1 := by
    have hs : s ∈ (F.interval (q 0)).carrier := hmax.1 (Set.mem_univ s)
    exact ((C0106.radial_identity S C F hF p v s).2 hs).trans
      (congrArg (fun w : Phase S => w.1) (hmax.2 (Set.mem_univ s)))
  have hcollision : fiberExponential F p (t • v) = fiberExponential F p ((-t) • v) := by
    rw [hexp, hexp]
    have htime : -t + P = t := by dsimp [t]; ring
    simpa only [htime] using congrArg (fun w : Phase S => w.1) (hperiodic (-t))
  -- Every admissible radius larger than t would contain both vectors.
  change (⨅ x, injAtValue g F x) ≤ ENNReal.ofReal t
  refine (iInf_le (injAtValue g F) p).trans ?_
  change sSup (ENNReal.ofReal '' {r : ℝ | 0 < r ∧ DiffeoBallValue g F p r}) ≤ _
  refine sSup_le ?_
  rintro _ ⟨r, ⟨hr, hball⟩, rfl⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra! htr
  have hinj := ((RegularExp.diffeo_ball_iff S g C F hC hF p r hr).mp hball).2.1
  have hpos_mem : t • v ∈ Specs.Geo0701.RegularExp.fiberBall g p r := by
    change tangentNorm g p (t • v) < r
    rwa [hnorm]
  have hneg_mem : (-t) • v ∈ Specs.Geo0701.RegularExp.fiberBall g p r := by
    change tangentNorm g p ((-t) • v) < r
    rwa [hnorm_neg]
  exact hdistinct (hinj hpos_mem hneg_mem hcollision)

theorem inj_le_half_closed_length : Specs.Geo0701.ClosedLengthBound.injLeHalfClosedLength.{u} := by
  intro n M _ _ S g C hC _ _ F hF P q hq
  obtain ⟨hunit, hlength⟩ := PeriodicFlow.unit_reparametrization g C hC P q hq
  rw [hlength]
  exact inj_le_half_unit_period g C hC F hF _ _ hunit

theorem two_mul_inj_le_ell : Specs.Geo0701.ClosedLengthBound.twoMulInjLeEll.{u} := by
  intro n M _ _ S g C hC hcomplete hn F hF
  change 2 * injValue g F ≤ sInf (Geo0701.Specs.ClosedGeodesics.closedGeodesicLengths g C)
  refine le_sInf ?_
  rintro _ ⟨P, q, hq, rfl⟩
  have h := inj_le_half_closed_length g C hC hcomplete hn F hF P q hq
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] at h
  rw [mul_comm]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).mp h

theorem inj_le_half_ell : Specs.Geo0701.ClosedLengthBound.injLeHalfEll.{u} := by
  intro n M _ _ S g C hC hcomplete hn F hF
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).mpr
  rw [mul_comm]
  exact two_mul_inj_le_ell g C hC hcomplete hn F hF

end Geo0701.ClosedLengthBound
