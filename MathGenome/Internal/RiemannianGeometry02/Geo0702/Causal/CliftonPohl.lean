import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CliftonPohl
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.CliftonGeodesic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

namespace Geo0702.Causal.CliftonPohl

open _root_.SmoothManifolds.SphereTorusData
open Specs.Geo0702.Causal.DilationQuotient Specs.Geo0702.Causal.CliftonPohl
open Set Filter Topology

private theorem sampleTime_lt (a : ℝ) (k : ℕ) : sampleTime a k < 1 :=
  sub_lt_self _ (Real.rpow_pos_of_pos (by norm_num) _)

private theorem sampleTime_tendsto (a : ℝ) :
    Tendsto (sampleTime a) atTop (𝓝[<] (1 : ℝ)) := by
  have ha : Tendsto (fun k : ℕ => (k : ℝ) + a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun k : ℕ => (2 : ℝ) ^ (-((k : ℝ) + a))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_atTop_of_base_lt_one (2⁻¹ : ℝ) (by norm_num) (by norm_num)).comp ha
    change Tendsto (fun k : ℕ => (2⁻¹ : ℝ) ^ ((k : ℝ) + a)) atTop (𝓝 0) at h
    simpa only [Real.inv_rpow (by norm_num : 0 ≤ (2 : ℝ)),
      Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))] using h
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall (sampleTime_lt a)⟩
  change Tendsto (fun k : ℕ => 1 - (2 : ℝ) ^ (-((k : ℝ) + a))) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow

private theorem logRadius_sample (p : ℝ → PuncturedPlane)
    (hp : ∀ t < 1, (p t).val 0 = 1 / (1 - t) ∧ (p t).val 1 = 0)
    (a : ℝ) (k : ℕ) :
    logRadius (p (sampleTime a k)) = (k : ℝ) + a := by
  let t := sampleTime a k
  have ht : t < 1 := sampleTime_lt a k
  have hu : 0 < 1 / (1 - t) := one_div_pos.mpr (sub_pos.mpr ht)
  have hr : radius (p t).val = 1 / (1 - t) := by
    rw [radius, squareSum, Fin.sum_univ_two, (hp t ht).1, (hp t ht).2]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hu.le]
  have htime : 1 - t = (2 : ℝ) ^ (-((k : ℝ) + a)) := by
    dsimp [t, sampleTime]
    ring
  change Real.logb 2 (radius (p t).val) = _
  rw [hr, htime, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), one_div, inv_inv,
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]

private theorem angle_sample (p : ℝ → PuncturedPlane)
    (hp : ∀ t < 1, (p t).val 0 = 1 / (1 - t) ∧ (p t).val 1 = 0)
    (a : ℝ) (k : ℕ) :
    (projectionValue (p (sampleTime a k))).2 = (a : Angle) := by
  change (logRadius (p (sampleTime a k)) : Angle) = _
  rw [logRadius_sample p hp, AddCircle.coe_add]
  have hk : ((k : ℝ) : Angle) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    exact ⟨(k : ℤ), by simp⟩
  rw [hk, zero_add]

theorem endpoint : EndpointType := by
  intro p hp c
  have h0 (k : ℕ) : (c (sampleTime 0 k)).2 = 0 := by
    change (projectionValue (p (sampleTime 0 k))).2 = 0
    simpa using angle_sample p hp 0 k
  have hhalf (k : ℕ) :
      (c (sampleTime (1 / 2) k)).2 = ((1 / 2 : ℝ) : Angle) :=
    angle_sample p hp (1 / 2) k
  have hne : (0 : Angle) ≠ ((1 / 2 : ℝ) : Angle) := by
    intro h
    have hmem : (1 / 2 : ℝ) ∈ Ico 0 1 := by norm_num
    have := (AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h.symm
    norm_num at this
  refine ⟨sampleTime_tendsto 0, sampleTime_tendsto _, h0, hhalf, hne, ?_⟩
  rintro ⟨y, hy⟩
  have hangle := (continuous_snd.tendsto y).comp hy
  have hz := hangle.comp (sampleTime_tendsto 0)
  have hh := hangle.comp (sampleTime_tendsto (1 / 2))
  have hz' : Tendsto (fun k => (c (sampleTime 0 k)).2) atTop (𝓝 (0 : Angle)) :=
    tendsto_const_nhds.congr (fun k => (h0 k).symm)
  have hh' : Tendsto (fun k => (c (sampleTime (1 / 2) k)).2) atTop
      (𝓝 ((1 / 2 : ℝ) : Angle)) :=
    tendsto_const_nhds.congr (fun k => (hhalf k).symm)
  exact hne ((tendsto_nhds_unique hz' hz).trans (tendsto_nhds_unique hh hh'))

theorem cliftonPohl : CliftonPohlType := by
  obtain ⟨hc, hconn, hquot, _⟩ := Geo0702.Causal.DilationQuotient.quotientGeometry
  obtain ⟨_, _, E, h, S, B, T, hE, hS, hT, e, he, hs, heval,
    g, g', o, o', X, Y, hmetric, hX, hY, _, _, _, hp, hdesc⟩ :=
    Geo0702.Causal.CliftonMetric.metricDescent
  have hisom p v w := (hdesc p v w).1
  have hfield p := (hdesc p (X p) (X p)).2.1
  have hfuture p v := (hdesc p v v).2.2.2
  obtain ⟨C, hC, _⟩ := Geo0702.Causal.PseudoConnection.exists_unique g.toPseudoMetric
  obtain ⟨C', hC', _⟩ := Geo0702.Causal.PseudoConnection.exists_unique g'.toPseudoMetric
  obtain ⟨q, hq, _, hr, hnull⟩ := Geo0702.Causal.CliftonGeodesic.geodesics
    S T e he hs heval g g' o o' X hp hmetric hX hisom hfuture C C' hC hC'
  refine ⟨hc, hconn, hquot, Geo0702.Causal.DilationQuotient.fibers,
    E, h, S, B, T, hE, hS, hT, e, he, hs, heval, g, g', o, o', X, Y, hp,
    hmetric, hX, hY, hisom, hfield, C', q, hC', hq, hr, ?_, ?_⟩
  · intro t ht
    exact (hnull t ht).2.2
  · rintro ⟨f, hf, hagree⟩
    have hlimit := hf.tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun _ ht => hagree ht)
    exact (endpoint (fun t => (q t).1) hq).2.2.2.2.2 ⟨f 1, hlimit⟩

end Geo0702.Causal.CliftonPohl
