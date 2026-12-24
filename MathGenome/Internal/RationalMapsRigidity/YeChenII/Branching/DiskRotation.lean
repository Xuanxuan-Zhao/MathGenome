import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.DiskRotation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.InnerRotation
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Filter Metric Set
open scoped Topology

namespace YeChenII

private lemma norm_le_of_normalized_disk_map
    {f : ℂ → ℂ} (hf : DiskSpec.HolomorphicOn DiskSpec.unitDisk f)
    (hm : MapsTo f DiskSpec.unitDisk DiskSpec.unitDisk) (h0 : f 0 = 0)
    {z : ℂ} (hz : z ∈ DiskSpec.unitDisk) : ‖f z‖ ≤ ‖z‖ := by
  apply Complex.norm_le_norm_of_mapsTo_ball (R := 1)
    (fun w hw => (hf.2 w hw).differentiableWithinAt)
    (hm.mono_right ball_subset_closedBall) h0
  exact mem_ball_zero_iff.mp hz

private noncomputable def logWeight (r : ℝ) (w : ℂ) : ℝ :=
  Real.log ((1 - ‖w‖ ^ 2) / (1 - r ^ 2))

private lemma circle_subset_disk {r : ℝ} (h₁ : r < 1) :
    sphere (0 : ℂ) r ⊆ DiskSpec.unitDisk := by
  intro z hz
  exact mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt h₁)

private lemma continuousOn_logWeight {r : ℝ} (hr : 0 ≤ r) (h₁ : r < 1) :
    ContinuousOn (logWeight r) (closedBall 0 r) := by
  have hδ : 0 < 1 - r ^ 2 := by nlinarith
  apply ((continuous_const.sub (continuous_norm.pow 2)).div_const _).continuousOn.log
  intro w hw
  have hw' := mem_closedBall_zero_iff.mp hw
  change ((1 - ‖w‖ ^ 2) / (1 - r ^ 2)) ≠ 0
  exact (div_pos (by nlinarith [norm_nonneg w]) hδ).ne'

/-- Pass the bound on a fixed circle through compact-open convergence. -/
private lemma circleLogBound_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ i, ContinuousOn (F i) DiskSpec.unitDisk)
    (hf : ContinuousOn f DiskSpec.unitDisk)
    (hFn : ∀ i, ∀ z ∈ DiskSpec.unitDisk, ‖F i z‖ ≤ ‖z‖)
    (hfn : ∀ z ∈ DiskSpec.unitDisk, ‖f z‖ ≤ ‖z‖)
    (hc : LimitSpec.TendstoLocallyUniformlyOn l dist (fun _ => DiskSpec.unitDisk) F
      DiskSpec.unitDisk f)
    {M r : ℝ} (hr : 0 < r) (h₁ : r < 1)
    (hB : ∀ i, Real.circleAverage (logWeight r ∘ F i) 0 r ≤ M) :
    Real.circleAverage (logWeight r ∘ f) 0 r ≤ M := by
  have hs := circle_subset_disk h₁
  have ballMap (g : ℂ → ℂ) (hg : ∀ z ∈ DiskSpec.unitDisk, ‖g z‖ ≤ ‖z‖) :
      MapsTo g (sphere 0 r) (closedBall 0 r) := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr ((hg z (hs hz)).trans (mem_sphere_zero_iff_norm.mp hz).le)
  have hcf := (continuousOn_logWeight hr.le h₁).comp (hf.mono hs) (ballMap f hfn)
  have hcu := (isCompact_closedBall (0 : ℂ) r).uniformContinuousOn_of_continuous
    (continuousOn_logWeight hr.le h₁)
  by_contra! h
  let ε := (Real.circleAverage (logWeight r ∘ f) 0 r - M) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hcu ε hε
  obtain ⟨i, hi⟩ := (hc.2 (sphere 0 r) (isCompact_sphere _ _) hs δ hδ).exists
  have hci := (continuousOn_logWeight hr.le h₁).comp ((hF i).mono hs) (ballMap (F i) (hFn i))
  have hfi := Real.circleAverage_mono (hcf.circleIntegrable hr.le)
    ((hci.add continuousOn_const).circleIntegrable hr.le) (c := 0) (R := r) (fun z hz => by
      rw [abs_of_pos hr] at hz
      have hdist := hclose (F i z) (ballMap (F i) (hFn i) hz)
        (f z) (ballMap f hfn hz) (hi z hz)
      rw [Real.dist_eq, abs_lt] at hdist
      change logWeight r (f z) ≤ logWeight r (F i z) + ε
      linarith)
  rw [Real.circleAverage_add (hci.circleIntegrable hr.le) (circleIntegrable_const _ _ _),
    Real.circleAverage_const] at hfi
  linarith [hB i]

/-- Bound the squared-modulus deficit by the chord inequality for the logarithm. -/
private lemma deficit_le_logWeight {r s : ℝ} (hr : 0 < r) (h₁ : r < 1)
    (hs : 0 ≤ s) (hsr : s ≤ r ^ 2) :
    r ^ 2 - s ≤ Real.log ((1 - s) / (1 - r ^ 2)) / (-Real.log (1 - r ^ 2)) := by
  let δ := 1 - r ^ 2
  have hδ : 0 < δ := by dsimp [δ]; nlinarith
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hδ₁ : δ < 1 := by dsimp [δ]; linarith
  have hs₁ : 0 < 1 - s := by dsimp [δ] at hδ; linarith
  have hneg : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ hδ₁)
  have ht : s / r ^ 2 ≤ 1 := (div_le_one hr2).2 hsr
  have hcomb : s / r ^ 2 * δ + (1 - s / r ^ 2) * 1 = 1 - s := by
    dsimp [δ]
    field_simp
    ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (show δ ∈ Ioi (0 : ℝ) from hδ) (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (div_nonneg hs hr2.le) (sub_nonneg.mpr ht) (by ring : s / r ^ 2 + (1 - s / r ^ 2) = 1)
  simp only [smul_eq_mul, hcomb, Real.log_one, mul_zero, add_zero] at hconc
  change r ^ 2 - s ≤ Real.log ((1 - s) / δ) / (-Real.log δ)
  rw [le_div_iff₀ hneg, Real.log_div hs₁.ne' hδ.ne']
  have hcoef : r ^ 2 - s ≤ 1 - s / r ^ 2 := by
    have hfactor : (r ^ 2 - s) * r ^ 2 ≤ r ^ 2 - s :=
      mul_le_of_le_one_right (sub_nonneg.mpr hsr) (by dsimp [δ] at hδ; linarith)
    calc
      r ^ 2 - s ≤ (r ^ 2 - s) / r ^ 2 := (le_div_iff₀ hr2).2 hfactor
      _ = 1 - s / r ^ 2 := by rw [sub_div, div_self hr2.ne']
  nlinarith [mul_le_mul_of_nonneg_right hcoef hneg.le]

private lemma circleSquareMean_limit {f : ℂ → ℂ}
    (hf : ContinuousOn f DiskSpec.unitDisk)
    (hfn : ∀ z ∈ DiskSpec.unitDisk, ‖f z‖ ≤ ‖z‖)
    {M : ℝ} (hB : ∀ r : ℝ, 0 < r → r < 1 → Real.circleAverage (logWeight r ∘ f) 0 r ≤ M) :
    Tendsto (fun r => Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hR : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := by
    have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioi 0 :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact hr.and eventually_mem_nhdsWithin
  have hpow : Tendsto (fun r : ℝ => r ^ 2) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1)).mono_left
      nhdsWithin_le_nhds).pow 2
  have hδ : Tendsto (fun r : ℝ => 1 - r ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    · exact hR.mono fun r hr => show 0 < 1 - r ^ 2 by nlinarith [hr.1, hr.2]
  have hlog : Tendsto (fun r : ℝ => -Real.log (1 - r ^ 2)) (𝓝[<] 1) atTop :=
    tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp hδ)
  have hlo : Tendsto (fun r : ℝ => r ^ 2 - M / (-Real.log (1 - r ^ 2))) (𝓝[<] 1) (𝓝 1) := by
    simpa using hpow.sub (hlog.const_div_atTop M)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hR] with r hr
    have hs := circle_subset_disk hr.2
    have hfi := (((hf.mono hs).norm).pow 2).circleIntegrable hr.1.le
    have hm : MapsTo f (sphere 0 r) (closedBall 0 r) :=
      fun z hz => mem_closedBall_zero_iff.mpr
        ((hfn z (hs hz)).trans (mem_sphere_zero_iff_norm.mp hz).le)
    let k := (-Real.log (1 - r ^ 2))⁻¹
    have hk : 0 ≤ k := inv_nonneg.mpr
      (neg_nonneg.mpr (Real.log_nonpos (by nlinarith [hr.1, hr.2]) (by nlinarith)))
    have hc := (continuousOn_logWeight hr.1.le hr.2).comp (hf.mono hs) hm
    have hci := (continuousOn_const.mul hc : ContinuousOn
      (fun z => k * (logWeight r ∘ f) z) (sphere 0 r)).circleIntegrable hr.1.le
    have hb := Real.circleAverage_mono ((circleIntegrable_const (r ^ 2) 0 r).sub hci) hfi
      (fun z hz => by
        rw [abs_of_pos hr.1] at hz
        have hns := mem_closedBall_zero_iff.mp (hm hz)
        have hd := deficit_le_logWeight hr.1 hr.2 (sq_nonneg ‖f z‖)
          (by nlinarith [norm_nonneg (f z)] : ‖f z‖ ^ 2 ≤ r ^ 2)
        dsimp [k, logWeight, Function.comp_apply]
        rw [div_eq_mul_inv, mul_comm] at hd
        linarith)
    rw [Real.circleAverage_sub (circleIntegrable_const _ _ _) hci, Real.circleAverage_const]
      at hb
    change r ^ 2 - Real.circleAverage (fun z => k * (logWeight r ∘ f) z) 0 r ≤
      Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r at hb
    have hsm := Real.circleAverage_fun_smul (f := logWeight r ∘ f) (c := 0) (R := r) (a := k)
    simp only [smul_eq_mul] at hsm
    rw [hsm] at hb
    rw [div_eq_mul_inv, mul_comm M]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (hB r hr.1 hr.2) hk) _).trans hb
  · filter_upwards [hR] with r hr
    have hs := circle_subset_disk hr.2
    apply Real.circleAverage_mono_on_of_le_circle
      ((((hf.mono hs).norm).pow 2).circleIntegrable hr.1.le)
    intro z hz
    rw [abs_of_pos hr.1] at hz
    have hn := hfn z (hs hz)
    rw [mem_sphere_zero_iff_norm.mp hz] at hn
    change ‖f z‖ ^ 2 ≤ 1
    nlinarith [hr.2, norm_nonneg (f z)]

theorem diskRotation : DiskRotationSpec.diskRotation_type := by
  intro ι l hl L L₀ M hL hm h0 hB hc hu
  have hzlim (z : ℂ) (hz : z ∈ DiskSpec.unitDisk) :
      Tendsto (fun n => L n z) l (𝓝 (L₀ z)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    exact (hc.2 {z} isCompact_singleton (singleton_subset_iff.mpr hz) ε hε).mono
      fun n hn => hn z (mem_singleton z)
  have hfn (z : ℂ) (hz : z ∈ DiskSpec.unitDisk) : ‖L₀ z‖ ≤ ‖z‖ :=
    le_of_tendsto (hzlim z hz).norm <| Eventually.of_forall
      (fun n => norm_le_of_normalized_disk_map (hL n) (hm n) (h0 n) hz)
  have hm₀ : MapsTo L₀ DiskSpec.unitDisk DiskSpec.unitDisk :=
    fun z hz => mem_ball_zero_iff.mpr ((hfn z hz).trans_lt (mem_ball_zero_iff.mp hz))
  have hzero : L₀ 0 = 0 := by
    have h := hfn 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1))
    exact norm_le_zero_iff.mp (by simpa using h)
  have hcont (g : ℂ → ℂ) (hg : DiskSpec.HolomorphicOn DiskSpec.unitDisk g) :
      ContinuousOn g DiskSpec.unitDisk := fun z hz => (hg.2 z hz).continuousAt.continuousWithinAt
  apply innerRotation L₀ hu hm₀ hzero
  apply circleSquareMean_limit (hcont L₀ hu.1) hfn
  intro r hr h₁
  exact circleLogBound_limit (fun n => hcont (L n) (hL n)) (hcont L₀ hu.1)
    (fun n z hz => norm_le_of_normalized_disk_map (hL n) (hm n) (h0 n) hz)
    hfn hc hr h₁ (fun n => hB n r hr h₁)

end YeChenII
