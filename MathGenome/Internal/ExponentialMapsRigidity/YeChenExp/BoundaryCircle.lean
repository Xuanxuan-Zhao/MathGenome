import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.BoundaryCircle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.RadialSubsequence
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.BoundaryUniqueness
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MissingRadii
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open Set Filter MeasureTheory Metric D12Complex
open scoped Topology ENNReal Interval

namespace YeChenExp

open Specs.YeChenExp.BoundaryCircle (boundary_circle_type)
open Specs.YeChenExp.RadialSubsequence (angleMeasure)
open Specs.YeChenExp.CircleParseval (trace two_pi_pos)
open private planeCharts_differentiable from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.RadialSubsequence

private theorem circleMap_mem_unitDisk {r : ℝ} (hr : r ∈ Ioo 0 1) (t : ℝ) :
    circleMap 0 r t ∈ unitDisk := by
  change circleMap 0 r t ∈ ball (0 : ℂ) 1
  rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem trace_eq (f : ℂ → ℂ) (r t : ℝ) :
    trace f r t = f (circleMap 0 r t) := by
  rw [circleMap_zero]
  rfl

private theorem exists_outer_radial_limits
    {p : ℂ} {ρ : ℝ} {U : Set ℂ} {π H : ℂ → ℂ} {v : ℂ} {S : Set ℂ}
    (hsub : U ⊆ disk p ρ) (hcover : PlaneHolomorphicCover unitDisk U π)
    (hH : HolomorphicOn U H) (hnc : ∃ z ∈ U, ∃ w ∈ U, H z ≠ H w)
    (hsep : ∃ ε > 0, ∀ z ∈ U, ε ≤ ‖H z - v‖) (hS : S.Countable)
    (hcluster : ∀ q ∈ frontier U ∩ disk p ρ, ∀ a : ℂ, ∀ z : ℕ → ℂ,
      (∀ j, z j ∈ U) → Tendsto z atTop (𝓝 q) →
      Tendsto (H ∘ z) atTop (𝓝 a) → a ∈ S) :
    ∃ (r : ℕ → ℝ) (q : ℝ → ℂ), (∀ j, r j ∈ Ioo 0 1) ∧
      ∀ᵐ t ∂angleMeasure,
        q t ∈ sphere p ρ ∧
        Tendsto (fun j ↦ π (circleMap 0 (r j) t)) atTop (𝓝 (q t)) := by
  obtain ⟨hmap, hsurj, _⟩ := hcover.2.2.1
  have hπ := planeCharts_differentiable hcover.2.1
  let b : ℂ → ℂ := fun z ↦ (H (π z) - v)⁻¹
  obtain ⟨ε, hε, hsep⟩ := hsep
  have hne : ∀ z ∈ unitDisk, H (π z) - v ≠ 0 := by
    intro z hz hzero
    have := hsep (π z) (hmap hz)
    rw [hzero, norm_zero] at this
    linarith
  have hb : HolomorphicOn unitDisk b := by
    refine ⟨hπ.1, fun z hz ↦ ?_⟩
    exact (((hH.2 _ (hmap hz)).comp z (hπ.2 _ hz)).sub_const v).inv (hne z hz)
  have hbounded : ∃ M : ℝ, ∀ z ∈ unitDisk, ‖b z‖ ≤ M := by
    refine ⟨ε⁻¹, fun z hz ↦ ?_⟩
    exact (norm_inv _).trans_le (inv_anti₀ hε (hsep _ (hmap hz)))
  have hbnc : ∃ z ∈ unitDisk, ∃ w ∈ unitDisk, b z ≠ b w := by
    obtain ⟨z, hz, w, hw, hzw⟩ := hnc
    obtain ⟨x, hx⟩ := hsurj ⟨z, hz⟩
    obtain ⟨y, hy⟩ := hsurj ⟨w, hw⟩
    have hx' : π x = z := congrArg Subtype.val hx
    have hy' : π y = w := congrArg Subtype.val hy
    refine ⟨x, x.prop, y, y.prop, fun heq ↦ hzw ?_⟩
    have heq' : H (π x) - v = H (π y) - v := inv_injective heq
    exact sub_left_inj.mp (hx' ▸ hy' ▸ heq')
  have hpBound : ∃ M : ℝ, ∀ z ∈ unitDisk, ‖π z‖ ≤ M := by
    refine ⟨ρ + ‖p‖, fun z hz ↦ ?_⟩
    have h := hsub (hmap hz)
    change dist (π z) p < ρ at h
    rw [dist_eq_norm] at h
    calc
      ‖π z‖ = ‖(π z - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖π z - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ ρ + ‖p‖ := add_le_add_left h.le _
  obtain ⟨P, B, r, _, _, hmono, hr, hrLim, _, hlim⟩ :=
    commonRadialSubsequence π b ⟨hπ, hpBound⟩ ⟨hb, hbounded⟩
  let E : Set ℂ := insert 0 ((fun a ↦ (a - v)⁻¹) '' S)
  have havoid : ∀ᵐ t ∂angleMeasure, B t ∉ E :=
    radial_boundary_avoids_countable b r B E hb hbounded hbnc
      (fun j ↦ ⟨(hr j).1.le, (hr j).2⟩) hmono.monotone hrLim
      (by
        filter_upwards [hlim] with t ht
        simpa only [trace_eq] using ht.2.1)
      ((hS.image _).insert _)
  refine ⟨r, P, hr, ?_⟩
  filter_upwards [hlim, havoid] with t ht htE
  let z : ℕ → ℂ := fun j ↦ π (circleMap 0 (r j) t)
  have hz : ∀ j, z j ∈ U := fun j ↦ hmap (circleMap_mem_unitDisk (hr j) t)
  have hzlim : Tendsto z atTop (𝓝 (P t)) := by
    simpa only [z, trace_eq] using ht.1
  have hqU := radialCoverLimit_mem_frontier U π hcover r hr t (P t) ht.1 ht.2.2
  have hqClosed : P t ∈ closedBall p ρ :=
    isClosed_closedBall.mem_of_tendsto hzlim
      (Eventually.of_forall fun j ↦ ball_subset_closedBall (hsub (hz j)))
  refine ⟨?_, hzlim⟩
  by_contra hsphere
  have hqD : P t ∈ disk p ρ :=
    lt_of_le_of_ne (mem_closedBall.mp hqClosed) (fun heq ↦ hsphere (mem_sphere.mpr heq))
  have hB : B t ≠ 0 := fun heq ↦ htE (heq ▸ mem_insert 0 _)
  have hblim : Tendsto (fun j ↦ b (circleMap 0 (r j) t)) atTop (𝓝 (B t)) := by
    simpa only [trace_eq] using ht.2.1
  have hinv := hblim.inv₀ hB
  have hHlim : Tendsto (H ∘ z) atTop (𝓝 (v + (B t)⁻¹)) := by
    change Tendsto (fun j ↦ H (z j)) atTop _
    simpa only [b, z, inv_inv, add_sub_cancel] using
      (tendsto_const_nhds (x := v)).add hinv
  have ha := hcluster (P t) ⟨hqU, hqD⟩ _ z hz hzlim hHlim
  apply htE
  right
  exact ⟨_, ha, by simp only [add_sub_cancel_left, inv_inv]⟩

private theorem harmonic_zero_of_radial_subsequence {u : ℂ → ℝ}
    (hu : HarmonicOn unitDisk u) {M : ℝ} (hM : ∀ z ∈ unitDisk, |u z| ≤ M)
    {r : ℕ → ℝ} (hr : ∀ j, r j ∈ Ioo 0 1)
    (hlim : ∀ᵐ t ∂angleMeasure,
      Tendsto (fun j ↦ u (circleMap 0 (r j) t)) atTop (𝓝 0)) :
    u 0 = 0 := by
  have hcont := hu.2.1.continuousOn
  have hmeas (j : ℕ) : AEStronglyMeasurable (fun t ↦ u (circleMap 0 (r j) t)) angleMeasure :=
    (hcont.comp_continuous (continuous_circleMap _ _) (circleMap_mem_unitDisk (hr j))).aestronglyMeasurable
  have hlimI : Tendsto (fun j ↦ ∫ t, u (circleMap 0 (r j) t) ∂angleMeasure) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (μ := angleMeasure) (fun _ ↦ M)
        hmeas (integrable_const M)
        (fun j ↦ Eventually.of_forall fun t ↦ by
          simpa only [Real.norm_eq_abs] using hM _ (circleMap_mem_unitDisk (hr j) t)) hlim)
  have hmean (j : ℕ) : Real.circleAverage u 0 (r j) = u 0 :=
    harmonic_mean_value unitDisk u hu 0 _ (hr j).1 (closedBall_subset_ball (hr j).2)
  have hav : Tendsto (fun j ↦ Real.circleAverage u 0 (r j)) atTop (𝓝 0) := by
    simpa only [Real.circleAverage_def, intervalIntegral.integral_of_le two_pi_pos.le,
      angleMeasure, smul_eq_mul, mul_zero] using (tendsto_const_nhds (x := (2 * Real.pi)⁻¹)).mul hlimI
  have hconst : Tendsto (fun j ↦ Real.circleAverage u 0 (r j)) atTop (𝓝 (u 0)) := by
    simp only [hmean]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hconst hav

theorem boundary_circle : boundary_circle_type := by
  intro p ρ U π H v S hU hsub hcover hH hnc hsep hS _ hcluster
  have hρ : 0 < ρ := by
    obtain ⟨z, hz⟩ := hU.1
    exact (dist_nonneg (x := z) (y := p)).trans_lt (hsub hz)
  let C := closedBall p (ρ / 2) \ U
  have hC : IsCompact C := (isCompact_closedBall _ _).diff hU.2.1
  have hCD : C ⊆ disk p ρ \ U :=
    sdiff_subset_sdiff_left (closedBall_subset_ball (by linarith))
  let J := radialDistances p C
  have hzero : volume J = 0 := by
    by_contra hpos
    have hpos' : 0 < volume J := bot_lt_iff_ne_bot.mpr hpos
    obtain ⟨σ, hσ⟩ := radial_probability_lift p C hC hpos'
    obtain ⟨hP, hedge, hbounds⟩ := missing_radii_potential p ρ U C hρ hU hsub hC hCD hpos' σ hσ
    let P := diskGreenPotential p ρ C σ
    obtain ⟨hmap, _, _⟩ := hcover.2.2.1
    have hπ := planeCharts_differentiable hcover.2.1
    have hu : HarmonicOn unitDisk (P ∘ π) := harmonic_pullback U unitDisk P π hP hπ hmap
    obtain ⟨r, q, hr, hlim⟩ := exists_outer_radial_limits hsub hcover hH hnc hsep hS hcluster
    have huLim : ∀ᵐ t ∂angleMeasure,
        Tendsto (fun j ↦ (P ∘ π) (circleMap 0 (r j) t)) atTop (𝓝 0) := by
      filter_upwards [hlim] with t ⟨hts, htlim⟩
      have hn : Tendsto (fun j ↦ ‖π (circleMap 0 (r j) t) - p‖) atTop (𝓝 ρ) := by
        have heq : ‖q t - p‖ = ρ := by rwa [mem_sphere, dist_eq_norm] at hts
        simpa only [heq] using (htlim.sub_const p).norm
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδbound⟩ := hedge ε hε
      filter_upwards [hn.eventually (Ioi_mem_nhds (sub_lt_self _ hδ))] with j hj
      simpa only [Real.dist_eq, sub_zero, Function.comp_apply] using
        hδbound _ (hmap (circleMap_mem_unitDisk (hr j) t)) hj
    have huBound (z : ℂ) (hz : z ∈ unitDisk) :
        |(P ∘ π) z| ≤ 2 * ρ * (1 + Real.log 2) / (volume J).toReal := by
      obtain ⟨hposP, h₁, h₂, h₃⟩ := hbounds _ (hmap hz)
      change |P (π z)| ≤ _
      rw [abs_of_pos hposP]
      exact h₁.trans (h₂.trans_eq h₃)
    have hEq := harmonic_zero_of_radial_subsequence hu huBound hr huLim
    have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
    exact (ne_of_gt (hbounds (π 0) (hmap h0)).1) hEq
  rw [ae_restrict_iff' measurableSet_Ioo]
  have hJ : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ J := by
    simpa [ae_iff] using hzero
  filter_upwards [hJ] with s hsJ hs z hz
  by_contra hzU
  have hdist : ‖z - p‖ = s := by simpa only [mem_sphere, dist_eq_norm] using hz
  have hzC : z ∈ C := by
    refine ⟨?_, hzU⟩
    rw [mem_closedBall, dist_eq_norm, hdist]
    exact hs.2.le
  exact hsJ ⟨z, hzC, hdist⟩

end YeChenExp
