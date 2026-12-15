import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KConeMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KRescaling
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KTangent
import Mathlib.Topology.MetricSpace.Cauchy

set_option autoImplicit false

open Filter
open scoped Topology

noncomputable section

namespace Geo05.TangentCone

open Directions

universe u

variable {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
  {hCBB : LocallyCBB k X} {h : AngleMetricExists k p}

/-- The cone cosine law also applies when either pair maps to the vertex. -/
theorem dist_fromPair_sq (hCBB : LocallyCBB k X) (h : AngleMetricExists k p)
    (r s : Set.Ici (0 : ℝ)) (ξ η : SpaceOfDirections h) :
    dist (fromPair hCBB h r ξ) (fromPair hCBB h s η) ^ 2 =
      r.val ^ 2 + s.val ^ 2 - 2 * r.val * s.val * Real.cos (dist ξ η) := by
  rw [dist_fromPair, KChord.chord_sq _ _ _ r.property s.property]

/-- A lower bound on the two radii controls angular separation by cone distance. -/
private theorem radial_dist_sq_lower {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    {r s : Set.Ioi (0 : ℝ)} (hr : c ≤ r.val) (hs : c ≤ s.val)
    {ξ η : SpaceOfDirections h} (hsep : ε ≤ dist ξ η) :
    (2 * c * c) * (1 - Real.cos ε) ≤
      dist (radial (hCBB := hCBB) r ξ) (radial s η) ^ 2 := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hε (directions_dist_mem h ξ η).2 hsep
  have hrs : 2 * c * c ≤ 2 * r.val * s.val :=
    mul_le_mul (mul_le_mul_of_nonneg_left hr zero_le_two) hs hc
      (mul_nonneg zero_le_two r.property.le)
  have hprod := mul_le_mul hrs (sub_le_sub_left hcos 1)
    (sub_nonneg.mpr (Real.cos_le_one ε))
    (mul_nonneg (mul_nonneg zero_le_two r.property.le) s.property.le)
  rw [dist_radial, KChord.chord_sq _ _ _ r.property.le s.property.le]
  nlinarith only [hprod, sq_nonneg (r.val - s.val)]

private theorem cauchySeq_directions_of_radial {c : ℝ} (hc : 0 < c)
    (r : ℕ → Set.Ioi (0 : ℝ)) (ξ : ℕ → SpaceOfDirections h)
    (hr : ∀ n, c ≤ (r n).val)
    (hu : CauchySeq (fun n => radial (hCBB := hCBB) (r n) (ξ n))) :
    CauchySeq ξ := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  by_cases hεπ : ε ≤ Real.pi
  · have hcos : Real.cos ε < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hεπ hε
    let q := (2 * c * c) * (1 - Real.cos ε)
    have hq : 0 < q :=
      mul_pos (mul_pos (mul_pos zero_lt_two hc) hc) (sub_pos.mpr hcos)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (Real.sqrt q) (Real.sqrt_pos.2 hq)
    refine ⟨N, fun m hm n hn => lt_of_not_ge fun hsep => ?_⟩
    have hlower := radial_dist_sq_lower (hCBB := hCBB) hc.le hε.le (hr m) (hr n) hsep
    have hupper := (sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg q)).2 (hN m hm n hn)
    rw [Real.sq_sqrt hq.le] at hupper
    exact (not_lt_of_ge hlower) hupper
  · exact ⟨0, fun m _ n _ =>
      (directions_dist_mem h (ξ m) (ξ n)).2.trans_lt (lt_of_not_ge hεπ)⟩

private theorem tendsto_radial {r : ℕ → Set.Ioi (0 : ℝ)} {R : Set.Ioi (0 : ℝ)}
    {ξ : ℕ → SpaceOfDirections h} {η : SpaceOfDirections h}
    (hr : Tendsto (fun n => (r n).val) atTop (𝓝 R.val))
    (hξ : Tendsto ξ atTop (𝓝 η)) :
    Tendsto (fun n => radial (hCBB := hCBB) (r n) (ξ n)) atTop (𝓝 (radial R η)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_radial, KChord.chord_eq_sqrt]
  have hcos := Real.continuous_cos.continuousAt.tendsto.comp
    (hξ.dist (tendsto_const_nhds (x := η)))
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp
    (((hr.pow 2).add (tendsto_const_nhds (x := R.val ^ 2))).sub
      ((((tendsto_const_nhds (x := (2 : ℝ))).mul hr).mul_const R.val).mul hcos))
  have hzero : R.val ^ 2 + R.val ^ 2 - 2 * R.val * R.val * Real.cos (dist η η) = 0 := by
    rw [dist_self, Real.cos_zero]
    ring
  rw [hzero, Real.sqrt_zero] at h
  exact h

/-- Every Cauchy sequence in the metric tangent cone converges. -/
instance completeSpace : CompleteSpace (TangentCone hCBB h) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hrC : CauchySeq (fun n => radius (u n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact ⟨N, fun m hm n hn =>
      (show dist (radius (u m)) (radius (u n)) ≤ dist (u m) (u n) by
        rw [Real.dist_eq]
        exact radius_diff_le_dist (u m) (u n)).trans_lt (hN m hm n hn)⟩
  obtain ⟨R, hR⟩ := cauchySeq_tendsto_of_complete hrC
  have hR0 : 0 ≤ R :=
    isClosed_Ici.mem_of_tendsto hR (Eventually.of_forall fun n => radius_nonneg (u n))
  rcases hR0.eq_or_lt with hzero | hpos
  · refine ⟨vertex, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    simpa only [dist_vertex_right, ← hzero] using hR
  · obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hR.eventually (eventually_gt_nhds (half_lt_self hpos)))
    have radialTail (n : ℕ) :
        ∃ (r : Set.Ioi (0 : ℝ)) (ξ : SpaceOfDirections h),
          u (n + N) = radial r ξ ∧ R / 2 ≤ r.val := by
      have hb : R / 2 < radius (u (n + N)) := hN _ (Nat.le_add_left N n)
      generalize he : u (n + N) = x at hb ⊢
      cases x with
      | vertex => exact ((half_pos hpos).not_gt hb).elim
      | radial r ξ => exact ⟨r, ξ, rfl, hb.le⟩
    choose r ξ he hr using radialTail
    have huTail : CauchySeq (fun n => u (n + N)) := hu.comp_tendsto (tendsto_add_atTop_nat N)
    have hRadial : CauchySeq (fun n => radial (hCBB := hCBB) (r n) (ξ n)) := by
      simpa only [← he] using huTail
    let := directions_complete h
    obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_directions_of_radial (half_pos hpos) r ξ hr hRadial)
    have hrLim : Tendsto (fun n => (r n).val) atTop (𝓝 R) := by
      have hh : Tendsto (fun n => radius (u (n + N))) atTop (𝓝 R) :=
        hR.comp (tendsto_add_atTop_nat N)
      simpa only [he, radius, ConeSpec.radius] using hh
    refine ⟨radial ⟨R, hpos⟩ η, (tendsto_add_atTop_iff_nat N).1 ?_⟩
    simpa only [he] using tendsto_radial (hCBB := hCBB) (R := ⟨R, hpos⟩) hrLim hη

theorem complete_metric (hGeo : Geodesic X) (hCBB : LocallyCBB k X) (p : X) :
    ∃ (h : AngleMetricExists k p) (m : MetricSpace (TangentCone hCBB h)),
      @CompleteSpace _ m.toUniformSpace ∧
        ∀ x y, @dist _ m.toDist x y = coneDist x y :=
  ⟨angleMetricOfLocallyCBB hGeo hCBB p, metricSpace, completeSpace, fun _ _ => rfl⟩

theorem eq_vertex_of_no_germs (hCBB : LocallyCBB k X) (h : AngleMetricExists k p)
    (hempty : IsEmpty (GeodesicGerm p)) (x : TangentCone hCBB h) : x = vertex :=
  eq_vertex_of_isEmpty (directions_isEmpty h hempty) x

/-- The cone distance of two genuine directions is the right rescaling limit. -/
theorem tendsto_rescaled_distance (hCBB : LocallyCBB k X) (h : AngleMetricExists k p)
    (a b : GermRepresentative p) (r s : Set.Ici (0 : ℝ)) :
    Tendsto (fun t : ℝ => t⁻¹ * dist (a.point (t * r.val)) (b.point (t * s.val)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (dist (fromPair hCBB h r (toDirection h a.toGerm))
        (fromPair hCBB h s (toDirection h b.toGerm)))) := by
  rw [dist_fromPair, toDirection_dist]
  exact KRescaling.tendstoRescaledDistance a b
    ((hasGermAngle_toGerm_iff _ _ _ _).mp
      (LowerAngles.jointLimitOfLocallyCBB hCBB p a.toGerm b.toGerm).1)
    r.property s.property

end Geo05.TangentCone
