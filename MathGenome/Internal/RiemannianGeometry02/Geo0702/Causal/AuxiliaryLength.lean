import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LipschitzCalculus
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Distance
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.AuxiliaryLength
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

set_option autoImplicit false

namespace Geo0702.Causal

open Set Filter MeasureTheory
open scoped Topology NNReal
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.BundleOperationsData
open P202.MetricData P202.CurveData P202.CompleteExponentialData
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.AuxiliaryLength
open Geo0702.Distance (fixedNorm smoothDistance)

open private FrozenCoordinates frozenCore frozenLinearEquiv fixedNorm_continuous
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Distance

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem fixedNorm_bounds (h : RiemannianMetric S) (i : TangentIndex S)
    (p : M) (hp : p ∈ i.val.source) :
    ∃ A B : ℝ≥0, ∀ w : Euclidean n,
      fixedNorm h i.val i.property p hp w ≤ A * ‖w‖ ∧
        ‖w‖ ≤ B * fixedNorm h i.val i.property p hp w := by
  let core := frozenCore h i p hp
  let : InnerProductSpace.Core ℝ (FrozenCoordinates n) := core
  let : NormedAddCommGroup (FrozenCoordinates n) := core.toNormedAddCommGroup
  let : NormedSpace ℝ (FrozenCoordinates n) := InnerProductSpace.Core.toNormedSpace
  let E : Euclidean n ≃L[ℝ] FrozenCoordinates n := frozenLinearEquiv.toContinuousLinearEquiv
  refine ⟨‖E.toContinuousLinearMap‖₊, ‖E.symm.toContinuousLinearMap‖₊, fun w => ⟨?_, ?_⟩⟩
  · exact E.toContinuousLinearMap.le_opNorm w
  · change ‖w‖ ≤ ‖E.symm.toContinuousLinearMap‖ * ‖E w‖
    simpa only [ContinuousLinearEquiv.coe_coe, E.symm_apply_apply] using
      E.symm.toContinuousLinearMap.le_opNorm (E w)

private theorem eventually_in_chart_ball (h : RiemannianMetric S)
    {c : ℝ → M} {J : Set ℝ} {t : ℝ} (hc : ContinuousWithinAt c J t)
    (i : TangentIndex S) (ht : c t ∈ i.val.source) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[J] t,
      c s ∈ i.val.source ∧
        fixedNorm h i.val i.property (c t) ht ((i.val (c s)).val - (i.val (c t)).val) < r := by
  let N := fixedNorm h i.val i.property (c t) ht
  have hcoord : ContinuousWithinAt (fun s => (i.val (c s)).val) J t :=
    (continuous_subtype_val.continuousAt.comp (i.val.continuousAt ht)).comp_continuousWithinAt hc
  have hN := (fixedNorm_continuous h i (c t) ht).continuousAt.comp_continuousWithinAt
    (hcoord.sub (continuousWithinAt_const (b := (i.val (c t)).val)))
  have hzero : N 0 = 0 := by simp [N, fixedNorm, tangentNorm, pairing]
  have hsource : ∀ᶠ s in 𝓝[J] t, c s ∈ i.val.source :=
    hc.tendsto (i.val.open_source.mem_nhds ht)
  refine hsource.and (hN.tendsto.eventually_lt_const ?_)
  change N ((i.val (c t)).val - (i.val (c t)).val) < r
  rwa [sub_self, hzero]

/-- At a time with both derivatives, a scalar distance function increases
at a rate bounded by the intrinsic speed of the curve. -/
private theorem deriv_distance_le_speed (h : RiemannianMetric S)
    [MetricSpace M] (hdist : ∀ p q : M, dist p q = smoothDistance h p q)
    (c : ℝ → M) (p : M) (t : ℝ)
    (hv : HasVelocityAt S c t (velocity S c t))
    (hf : DifferentiableAt ℝ (fun s => dist (c s) p) t) :
    deriv (fun s => dist (c s) p) t ≤ speed h c t := by
  obtain ⟨hc, e, he, hs, hcurve⟩ := hv
  let i : TangentIndex S := ⟨e, he⟩
  let N := fixedNorm h e he (c t) hs
  let f : ℝ → ℝ := fun s => dist (c s) p
  let z : ℝ → Euclidean n := fun s => (e (c s)).val
  let w := (tangentStructure S).fiberCoordinates.equiv
    e he (c t) hs (velocity S c t)
  have hN : N w = speed h c t := by
    change tangentNorm h (c t) (_ : TangentSpace S (c t)) = tangentNorm h (c t) (velocity S c t)
    simp [w]
  have hzero : N 0 = 0 := by simp [N, fixedNorm, tangentNorm, pairing]
  have hsmul (r : ℝ) (y : Euclidean n) : N (r • y) = |r| * N y := by
    simp only [N, fixedNorm, map_smul, P202.Geometry.SmoothMetrics.tangentNorm_smul]
  have hfactor (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
      |deriv f t| ≤ (1 + ε) * speed h c t := by
    obtain ⟨R, hR, _, hball⟩ := Geo0702.Distance.localComparison h (c t) e he hs ε hε hε1
    let F := 𝓝[≠] t
    have hnear : ∀ᶠ s in F, c s ∈ e.source ∧ N (z s - z t) < R / 4 := by
      have hh := eventually_in_chart_ball h (J := univ) hc.continuousWithinAt i hs
        (show 0 < R / 4 by positivity)
      rw [nhdsWithin_univ] at hh
      exact hh.filter_mono (show F ≤ 𝓝 t from nhdsWithin_le_nhds)
    have hbase : N (z t - z t) < R / 4 := by rw [sub_self, hzero]; positivity
    have hleft : Tendsto (fun s => |slope f t s|) F (𝓝 |deriv f t|) :=
      continuous_abs.continuousAt.tendsto.comp (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt)
    have hright : Tendsto (fun s => (1 + ε) * N (slope z t s)) F
        (𝓝 ((1 + ε) * speed h c t)) := by
      rw [← hN]
      exact ((continuous_const.mul (fixedNorm_continuous h i (c t) hs)).continuousAt.tendsto).comp
        (hasDerivAt_iff_tendsto_slope.mp hcurve)
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [hnear] with s hs'
    have hdist' := (hball _ hs _ hs'.1 hbase hs'.2).2
    rw [← hdist, dist_comm] at hdist'
    have hdiff := (abs_dist_sub_le (c s) (c t) p).trans hdist'
    rw [slope_def_field, slope_def_module, hsmul, abs_div, abs_inv, div_eq_inv_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hdiff (by positivity)
  apply (le_abs_self _).trans
  apply ge_of_tendsto (f := fun ε : ℝ => (1 + ε) * speed h c t) (x := 𝓝[>] (0 : ℝ))
  · have hcont : Continuous (fun ε : ℝ => (1 + ε) * speed h c t) :=
      (continuous_const.add continuous_id).mul continuous_const
    have hlim := hcont.continuousAt (x := (0 : ℝ))
    have hh : ContinuousWithinAt (fun ε : ℝ => (1 + ε) * speed h c t) (Ioi 0) 0 :=
      hlim.continuousWithinAt
    simpa only [add_zero, one_mul] using hh.tendsto
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with ε hε hε1
    exact hfactor ε hε hε1

variable [PreconnectedSpace M]

private theorem lengthDistance_metric (h : RiemannianMetric S) :
    ∃ d : MetricSpace M,
      d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace M) ∧
      ∀ p q, @dist _ d.toDist p q = lengthDistance h p q := by
  obtain ⟨d, ht, hd⟩ := Geo0702.Distance.smoothDistance_metric h
  exact ⟨d, ht, fun p q => (hd p q).trans (Geo0702.Distance.lengthDistance_eq h p q)⟩

/-- Chartwise local Lipschitz regularity on the compact interval is equivalent
to a single Lipschitz estimate for the auxiliary length distance. -/
theorem charts_iff_distance_lipschitz : ChartsIffDistanceLipschitz.{u} := by
  intro n M _ _ S h c a b
  obtain ⟨d, htop, hdist⟩ := lengthDistance_metric h
  let : MetricSpace M := d
  have hd (p q : M) : dist p q = smoothDistance h p q :=
    (hdist p q).trans (Geo0702.Distance.lengthDistance_eq h p q).symm
  let J := Icc a b
  constructor
  · intro hc
    have hlocal : LocallyLipschitzOn J c := by
      intro t ht
      obtain ⟨e, he, hs, U, hU, _, K, hK⟩ := hc.2 t ht
      obtain ⟨R, hR, _, hball⟩ := Geo0702.Distance.localComparison h (c t) e he hs
        (1/2) (by norm_num) (by norm_num)
      obtain ⟨A, _, hA⟩ := fixedNorm_bounds h ⟨e, he⟩ (c t) hs
      let V := {s | c s ∈ e.source ∧
        fixedNorm h e he (c t) hs ((e (c s)).val - (e (c t)).val) < R / 4}
      have hV : V ∈ 𝓝[J] t :=
        eventually_in_chart_ball h (hc.1 t ht) ⟨e, he⟩ hs (by positivity)
      refine ⟨(3/2 : ℝ≥0) * A * K, U ∩ V, inter_mem hU hV, LipschitzOnWith.of_dist_le_mul ?_⟩
      intro s hs' q hq
      rw [hd]
      calc
        smoothDistance h (c s) (c q) ≤ (1 + 1/2) *
            fixedNorm h e he (c t) hs ((e (c q)).val - (e (c s)).val) :=
          (hball _ hs'.2.1 _ hq.2.1 hs'.2.2 hq.2.2).2
        _ ≤ (1 + 1/2) * (A * ‖(e (c q)).val - (e (c s)).val‖) :=
          mul_le_mul_of_nonneg_left (hA _).1 (by norm_num)
        _ ≤ (((3/2 : ℝ≥0) * A * K : ℝ≥0) : ℝ) * dist s q := by
          rw [← dist_eq_norm, dist_comm ((e (c q)).val)]
          push_cast
          have hbound := hK.dist_le_mul _ hs'.1 _ hq.1
          calc
            _ ≤ (1 + 1/2) * (A * (K * dist s q)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound A.coe_nonneg)
                (by norm_num)
            _ = _ := by ring
    obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact isCompact_Icc
    refine ⟨K, K.coe_nonneg, fun s hs t ht => ?_⟩
    simpa only [hdist, Real.dist_eq] using hK.dist_le_mul _ hs _ ht
  · rintro ⟨K, hK, hlip⟩
    let C : ℝ≥0 := ⟨K, hK⟩
    have hL : LipschitzOnWith C c J := LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      change dist (c s) (c t) ≤ K * dist s t
      simpa only [hdist, Real.dist_eq] using hlip s hs t ht
    have hc := hL.continuousOn
    rw [htop] at hc
    refine ⟨hc, fun t ht => ?_⟩
    obtain ⟨e, he, hs⟩ := S.smoothStructure.property.1.1 (c t)
    obtain ⟨R, hR, _, hball⟩ := Geo0702.Distance.localComparison h (c t) e he hs
      (1/2) (by norm_num) (by norm_num)
    obtain ⟨_, B, hB⟩ := fixedNorm_bounds h ⟨e, he⟩ (c t) hs
    let V := {s | c s ∈ e.source ∧
      fixedNorm h e he (c t) hs ((e (c s)).val - (e (c t)).val) < R / 4}
    have hV : V ∈ 𝓝[J] t :=
      eventually_in_chart_ball h (hc t ht) ⟨e, he⟩ hs (by positivity)
    refine ⟨e, he, hs, J ∩ V, inter_mem self_mem_nhdsWithin hV, fun s hs => hs.2.1,
      2 * B * C, LipschitzOnWith.of_dist_le_mul ?_⟩
    intro s hs' q hq
    have hlo := (hball _ hq.2.1 _ hs'.2.1 hq.2.2 hs'.2.2).1
    rw [← hd, dist_comm] at hlo
    have hN : fixedNorm h e he (c t) hs ((e (c s)).val - (e (c q)).val) ≤
        2 * dist (c s) (c q) := by linarith
    rw [dist_eq_norm]
    push_cast
    calc
      _ ≤ B * fixedNorm h e he (c t) hs ((e (c s)).val - (e (c q)).val) := (hB _).2
      _ ≤ B * (2 * dist (c s) (c q)) := mul_le_mul_of_nonneg_left hN B.coe_nonneg
      _ ≤ B * (2 * (K * dist s q)) := by
        gcongr
        exact hL.dist_le_mul _ hs'.1 _ hq.1
      _ = _ := by
        change B * (2 * (K * dist s q)) = 2 * (B : ℝ) * K * dist s q
        ring

/-- A length-distance Lipschitz constant bounds every witnessed intrinsic
velocity on the interval, including one-sided velocities at its endpoints. -/
theorem speed_le_distance_lipschitz : SpeedLeDistanceLipschitz.{u} := by
  intro n M _ _ S h c a b hab K hK hlip t ht w hw
  apply Geo0702.Distance.infinitesimalSpeedBound h (c t) c hab _ K hK _ t ht w hw
  · simp [PreconnectedSpace.connectedComponent_eq_univ]
  · intro s hs r hr
    rw [Geo0702.Distance.lengthDistance_eq]
    exact hlip s hs r hr


/-- The auxiliary distance between endpoints of a subarc is bounded by its
integrated Riemannian speed. -/
theorem distance_le_integral_speed : DistanceLeIntegralSpeed.{u} := by
  intro n M _ _ S h c a b hc u hu v hv huv
  obtain ⟨d, _, hdist⟩ := lengthDistance_metric h
  let : MetricSpace M := d
  have hd (p q : M) : dist p q = smoothDistance h p q :=
    (hdist p q).trans (Geo0702.Distance.lengthDistance_eq h p q).symm
  obtain ⟨K, hK, hlip⟩ := (charts_iff_distance_lipschitz h c a b).mp hc
  let f : ℝ → ℝ := fun s => dist (c s) (c u)
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have hL : LipschitzOnWith ⟨K, hK⟩ f (uIcc u v) := by
    rw [uIcc_of_le huv]
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have hbound := dist_dist_dist_le_left (c s) (c t) (c u)
    change dist (f s) (f t) ≤ K * dist s t
    exact hbound.trans (by simpa only [hdist, Real.dist_eq] using hlip s (hsub hs) t (hsub ht))
  have hAC := hL.absolutelyContinuousOnInterval
  have hvel := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hu.1 hv.2) le_rfl) (velocity_ae hc)
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioo u v), DifferentiableAt ℝ f t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hAC.ae_differentiableAt] with t ht ht'
    exact ht (by rw [uIcc_of_le huv]; exact Ioo_subset_Icc_self ht')
  have hbound : deriv f ≤ᵐ[volume.restrict (Icc u v)] speed h c := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hvel, hdiff] with t ht ht'
    exact deriv_distance_le_speed h hd c (c u) t ht.1 ht'
  have hspeed := (speeds_intervalIntegrable (hu.1.trans (hu.2)) hc).1 h
  have hspeed' := hspeed.mono_set (by rwa [uIcc_of_le huv, uIcc_of_le (hu.1.trans hu.2)])
  calc
    lengthDistance h (c u) (c v) = f v - f u := by
      rw [← hdist, dist_comm]
      simp [f]
    _ = ∫ t in u..v, deriv f t := hAC.integral_deriv_eq_sub.symm
    _ ≤ ∫ t in u..v, speed h c t :=
      intervalIntegral.integral_mono_ae_restrict huv hAC.intervalIntegrable_deriv hspeed' hbound

/-- An almost everywhere upper bound for the auxiliary speed gives the same
Lipschitz constant for the length distance. -/
theorem distance_lipschitz_of_speed_bound : DistanceLipschitzOfSpeedBound.{u} := by
  intro n M _ _ S h c a b hc K hK hspeed u hu v hv
  obtain ⟨d, _, hdist⟩ := lengthDistance_metric h
  let : MetricSpace M := d
  have hordered (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      lengthDistance h (c s) (c t) ≤ K * (t - s) := by
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hi := ((speeds_intervalIntegrable (hs.1.trans hs.2) hc).1 h).mono_set
      (by rwa [uIcc_of_le hst, uIcc_of_le (hs.1.trans hs.2)])
    have hle : speed h c ≤ᵐ[volume.restrict (Icc s t)] fun _ => K := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hs.1 ht.2) le_rfl) hspeed
    calc
      lengthDistance h (c s) (c t) ≤ ∫ r in s..t, speed h c r :=
        distance_le_integral_speed h hc s hs t ht hst
      _ ≤ ∫ _ in s..t, K :=
        intervalIntegral.integral_mono_ae_restrict hst hi (intervalIntegrable_const) hle
      _ = K * (t - s) := by simp [mul_comm]
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hordered u v hu hv huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu), ← hdist, dist_comm, hdist]
    exact hordered v u hv hu hvu

end Geo0702.Causal
