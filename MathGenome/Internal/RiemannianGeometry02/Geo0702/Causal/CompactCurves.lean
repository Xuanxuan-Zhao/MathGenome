import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CompactCurves
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.CompactLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.CausalLimit
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AuxiliaryLength
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Order.Interval.Set.ProjIcc

set_option autoImplicit false

namespace Geo0702.Causal.CompactCurves

open SmoothManifolds.AtlasData (SmoothManifold)
open P202.MetricData (RiemannianMetric)
open P202.CurveData (speed)
open P202.CompleteExponentialData (lengthDistance)
open Specs.Geo0702.Causal.CompactCurves
open Set Filter MeasureTheory BoundedContinuousFunction
open scoped Topology

universe u

/-- The length bound applies on every compact parameter interval. -/
theorem compactLengthBound : CompactLengthBound.{u} :=
  Geo0702.Causal.compactLengthBound

private theorem speed_le_of_normalized_length
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (h : RiemannianMetric S) (c : ℝ → M) {B v : ℝ}
    (hv : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), speed h c t = v)
    (hB : (∫ t in (0 : ℝ)..1, speed h c t) ≤ B) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), speed h c t ≤ B := by
  have hEq : (∫ t in (0 : ℝ)..1, speed h c t) = ∫ _ in (0 : ℝ)..1, v := by
    apply intervalIntegral.integral_congr_ae_restrict
    rwa [uIoc_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
  have hvB : v ≤ B := by simpa [hEq] using hB
  exact hv.mono fun _ ht => ht.le.trans hvB

theorem compactCausalArcs : CompactCausalArcs.{u} := by
  intro n M _ S X hX h K hK cSeq hc
  let : ConnectedSpace M := X.connected
  obtain ⟨d, htop, hd⟩ := Geo0702.Distance.smoothDistance_metric h
  let : MetricSpace M := d.replaceTopology htop.symm
  have hdist (p q : M) : dist p q = lengthDistance h p q :=
    (hd p q).trans (Geo0702.Distance.lengthDistance_eq h p q)
  obtain ⟨B, hB, hlen⟩ := compactLengthBound X hX h K hK
  let J := Icc (0 : ℝ) 1
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  have hLip (j : ℕ) : LipschitzWith ⟨B, hB⟩ (fun t : J => cSeq j t) := by
    obtain ⟨hcausal, hmaps, v, hv⟩ := hc j
    have hspeed := speed_le_of_normalized_length h (cSeq j) hv
      (hlen (cSeq j) 0 1 hcausal hmaps)
    have hbound := distance_lipschitz_of_speed_bound h hcausal.2.1 B hB hspeed
    apply LipschitzWith.of_dist_le_mul
    intro s t
    change dist (cSeq j s) (cSeq j t) ≤ B * dist s t
    simpa only [hdist, Subtype.dist_eq, Real.dist_eq] using hbound s s.property t t.property
  let F (j : ℕ) : J →ᵇ M := mkOfCompact ⟨_, (hLip j).continuous⟩
  have hRange (f : J →ᵇ M) (t : J) (hf : f ∈ range F) : f t ∈ K := by
    obtain ⟨j, rfl⟩ := hf
    exact (hc j).2.1 t.property
  have hEqui : Equicontinuous ((↑) : range F → J → M) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => B * r)
    · have hcont : ContinuousAt (fun r : ℝ => B * r) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      simpa only [mul_zero] using hcont.tendsto
    · intro s t f
      obtain ⟨j, hj⟩ := f.property
      rw [← hj]
      exact (hLip j).dist_le_mul s t
  have hCompact := arzela_ascoli K hK (range F) hRange hEqui
  obtain ⟨f, _, φ, hφ, hlim⟩ :=
    hCompact.tendsto_subseq (fun j => subset_closure (mem_range_self j))
  have hPoint (t : J) : Tendsto (fun j => F (φ j) t) atTop (𝓝 (f t)) :=
    ((lipschitz_eval_const t).continuous.tendsto f).comp hlim
  have hfRange (t : J) : f t ∈ K :=
    hK.isClosed.mem_of_tendsto (hPoint t) (Eventually.of_forall fun j => (hc (φ j)).2.1 t.property)
  have hfLip (s t : J) : dist (f s) (f t) ≤ B * dist s t :=
    le_of_tendsto ((hPoint s).dist (hPoint t))
      (Eventually.of_forall fun j => (hLip (φ j)).dist_le_mul s t)
  let c (t : ℝ) := f (projIcc 0 1 zero_le_one t)
  have hc_eq (t : ℝ) (ht : t ∈ J) : c t = f ⟨t, ht⟩ := by
    change f (projIcc 0 1 zero_le_one t) = f ⟨t, ht⟩
    rw [projIcc_of_mem _ ht]
  have hcLip : ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ J, ∀ t ∈ J,
      lengthDistance h (c s) (c t) ≤ L * |s - t| := by
    refine ⟨B, hB, fun s hs t ht => ?_⟩
    rw [hc_eq s hs, hc_eq t ht, ← hdist]
    exact hfLip ⟨s, hs⟩ ⟨t, ht⟩
  have hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ J,
      lengthDistance h (c t) (cSeq (φ j) t) < ε := by
    intro ε hε
    have hUniform := Metric.tendstoUniformly_iff.mp (tendsto_iff_tendstoUniformly.mp hlim)
    filter_upwards [hUniform ε hε] with j hj t ht
    rw [← hdist, hc_eq t ht]
    exact hj ⟨t, ht⟩
  have hcausal := CausalLimit.futureCausal_of_uniform_limit X h
    (fun j => cSeq (φ j)) c (fun j => (hc (φ j)).1) hunif hcLip
  refine ⟨φ, c, hφ, hcausal, ?_, hcLip, hunif⟩
  intro t ht
  rw [hc_eq t ht]
  exact hfRange ⟨t, ht⟩

theorem compactCausalArcsWithConvergingEndpoints : CompactCausalArcsWithConvergingEndpoints.{u} := by
  intro n M _ S X hX h K hK cSeq hc p q hp hq
  obtain ⟨φ, c, hφc⟩ := compactCausalArcs X hX h K hK cSeq hc
  let : ConnectedSpace M := X.connected
  obtain ⟨d, htop, hd⟩ := Geo0702.Distance.smoothDistance_metric h
  let : MetricSpace M := d.replaceTopology htop.symm
  have hdist (x y : M) : dist x y = lengthDistance h x y :=
    (hd x y).trans (Geo0702.Distance.lengthDistance_eq h x y)
  have hPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun j => cSeq (φ j) t) atTop (𝓝 (c t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hφc.2.2.2.2 ε hε] with j hj
    rw [dist_comm, hdist]
    exact hj t ht
  have hφ := hφc.1.tendsto_atTop
  exact ⟨φ, c, hφc,
    tendsto_nhds_unique (hPoint 0 ⟨le_rfl, zero_le_one⟩) (hp.comp hφ),
    tendsto_nhds_unique (hPoint 1 ⟨zero_le_one, le_rfl⟩) (hq.comp hφ)⟩

theorem compactCausalArcsWithFixedEndpoints : CompactCausalArcsWithFixedEndpoints.{u} := by
  intro n M _ S X hX h K hK cSeq hc p q hp hq
  apply compactCausalArcsWithConvergingEndpoints X hX h K hK cSeq hc p q
  · simpa only [hp] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => p) atTop (𝓝 p))
  · simpa only [hq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => q) atTop (𝓝 q))

end Geo0702.Causal.CompactCurves
