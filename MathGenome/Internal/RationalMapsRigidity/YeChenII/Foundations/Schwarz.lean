import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Schwarz
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.SchwarzPick
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ElementaryMaps
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace YeChenII

open Set Metric MeasureTheory Filter
open scoped Topology
open D12Complex (DiskPhi DiskPhiInv IsBiholomorphism BiholomorphicPair)
open SchwarzSpec (diskDensity diskDistance IsSmoothPath weightedLength)
local notation "𝔻" => DiskSpec.unitDisk

noncomputable def diskDensity_conditional : SchwarzSpec.diskDensity_type := diskDensity
noncomputable def diskDistance_conditional : SchwarzSpec.diskDistance_type := diskDistance

private lemma inDisk_iff (z : ℂ) : z ∈ 𝔻 ↔ ‖z‖ < 1 :=
  mem_ball_zero_iff

private lemma zero_mem_disk : (0 : ℂ) ∈ 𝔻 := by
  simp [inDisk_iff]

private lemma disk_gap {z : ℂ} (hz : z ∈ 𝔻) : 0 < 1 - ‖z‖ ^ 2 :=
  by nlinarith [norm_nonneg z, (inDisk_iff z).mp hz]

private lemma norm_in_artanh {z : ℂ} (hz : z ∈ 𝔻) : ‖z‖ ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [norm_nonneg z], (inDisk_iff z).mp hz⟩

theorem diskAutomorphism_normalized_conditional :
    SchwarzSpec.diskAutomorphism_normalized_type := by
  intro a ha
  exact ⟨D12Complex.DiskAutomorphisms.phi_biholomorphicPair a ha,
    by simp [DiskPhi], by simp [DiskPhiInv]⟩

theorem diskAutomorphism_classification_conditional :
    SchwarzSpec.diskAutomorphism_classification_type :=
  ⟨D12Complex.DiskAutomorphisms.classification,
    D12Complex.DiskAutomorphisms.rotation_phi_automorphism⟩

theorem diskAutomorphism_fix_zero_conditional :
    SchwarzSpec.diskAutomorphism_fix_zero_type := by
  intro f h0
  constructor
  · rintro ⟨g, hg⟩
    exact D12Complex.DiskAutomorphisms.rotation_of_pair_fix_zero hg h0
  · rintro ⟨c, hc, he⟩
    have hci : ‖c⁻¹‖ = 1 := by simp [hc]
    have hcn : c ≠ 0 := by rintro rfl; simp at hc
    have hp := D12Complex.Schwarz.rotation_converse c hc
    have hq := D12Complex.Schwarz.rotation_converse c⁻¹ hci
    refine ⟨fun z => c⁻¹ * z, ⟨isOpen_ball, fun z hz => ?_⟩, hq.1,
      fun z hz => he hz ▸ hp.2.1 hz, hq.2.1, ?_, ?_⟩
    · have h : f =ᶠ[𝓝 z] (fun z => c * z) :=
        (show ∀ᶠ w in 𝓝 z, w ∈ 𝔻 from isOpen_ball.mem_nhds hz).mono fun _ hw => he hw
      exact (hp.1.2 z hz).congr_of_eventuallyEq h
    · intro z hz
      rw [he hz]
      simp [hcn]
    · intro z hz
      rw [he (hq.2.1 hz)]
      simp [hcn]

private lemma phi_maps {a : ℂ} (ha : a ∈ 𝔻) : MapsTo (DiskPhi a) 𝔻 𝔻 :=
  (diskAutomorphism_normalized_conditional a ha).1.2.2.1

theorem diskSchwarzPick_conditional : SchwarzSpec.diskSchwarzPick_type := by
  intro f hf hm a ha
  constructor
  · intro z hz
    unfold diskDistance
    gcongr
    apply Real.artanh_le_artanh (norm_in_artanh (phi_maps (hm ha) (hm hz))).1
      (norm_in_artanh (phi_maps ha hz)).2
    exact D12Complex.SchwarzPick.value_le f hf hm a ha z hz
  · have h := D12Complex.SchwarzPick.derivative_le f hf hm a ha
    unfold diskDensity
    convert mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring

theorem diskSchwarzPick_eq_iff_conditional : SchwarzSpec.diskSchwarzPick_eq_iff_type := by
  intro f hf hm a ha
  constructor
  · intro z hz hza
    unfold diskDistance
    rw [mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)]
    rw [(Real.strictMonoOn_artanh.injOn.eq_iff
      (norm_in_artanh (phi_maps (hm ha) (hm hz))) (norm_in_artanh (phi_maps ha hz)))]
    exact D12Complex.SchwarzPick.value_eq_iff f hf hm a ha z hz hza
  · have h := D12Complex.SchwarzPick.derivative_eq_iff f hf hm a ha
    change (_ ↔ IsBiholomorphism (ball 0 1) (ball 0 1) f)
    rw [← h]
    unfold diskDensity
    rw [show 2 / (1 - ‖f a‖ ^ 2) * ‖deriv f a‖ =
        2 * (‖deriv f a‖ / (1 - ‖f a‖ ^ 2)) by ring,
      show 2 / (1 - ‖a‖ ^ 2) = 2 * (1 / (1 - ‖a‖ ^ 2)) by ring,
      mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)]

private lemma diskAutomorphism_distance {f : ℂ → ℂ}
    (hf : IsBiholomorphism 𝔻 𝔻 f) {a b : ℂ} (ha : a ∈ 𝔻) (hb : b ∈ 𝔻) :
    diskDistance (f a) (f b) = diskDistance a b := by
  have h := (D12Complex.SchwarzPick.automorphism_equalities f hf a ha).1 b hb
  exact congrArg (fun x : ℝ => 2 * Real.artanh x) h

private lemma diskAutomorphism_density {f : ℂ → ℂ}
    (hf : IsBiholomorphism 𝔻 𝔻 f) {a : ℂ} (ha : a ∈ 𝔻) :
    diskDensity (f a) * ‖deriv f a‖ = diskDensity a := by
  obtain ⟨g, hg⟩ := hf
  exact (diskSchwarzPick_eq_iff_conditional f hg.1 hg.2.2.1 a ha).2.mpr ⟨g, hg⟩

private lemma diskDistance_zero (z : ℂ) : diskDistance 0 z = 2 * Real.artanh ‖z‖ := by
  simp [diskDistance, DiskPhi]

private lemma smoothPath_comp {U V : Set ℂ} {a b : ℂ} {γ : ℝ → ℂ} {f : ℂ → ℂ}
    (hγ : IsSmoothPath U a b γ) (hf : DiskSpec.HolomorphicOn U f) (hm : MapsTo f U V) :
    IsSmoothPath V (f a) (f b) (f ∘ γ) := by
  refine ⟨by simp [hγ.1], by simp [hγ.2.1], hm.comp hγ.2.2.1, fun t ht => ?_⟩
  have hdiff : DifferentiableOn ℂ f U := fun z hz => (hf.2 z hz).differentiableWithinAt
  have hc : AnalyticAt ℝ f (γ t) :=
    (hdiff.analyticAt (hf.1.mem_nhds (hγ.2.2.1 ht))).restrictScalars
  exact hc.contDiffAt.comp t (hγ.2.2.2 t ht)

private lemma weightedLength_comp {U : Set ℂ} {a b : ℂ} {γ : ℝ → ℂ}
    {f : ℂ → ℂ} {ρ σ : ℂ → ℝ} (hγ : IsSmoothPath U a b γ)
    (hf : DiskSpec.HolomorphicOn U f)
    (hρ : ∀ z ∈ U, σ (f z) * ‖deriv f z‖ = ρ z) :
    weightedLength σ (f ∘ γ) = weightedLength ρ γ := by
  unfold weightedLength
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hdt := (hγ.2.2.2 t ht).differentiableAt (by simp)
  have hd := ((hf.2 (γ t) (hγ.2.2.1 ht)).hasDerivAt.comp t hdt.hasDerivAt).deriv
  dsimp only [Function.comp_apply]
  rw [hd, norm_mul, ← mul_assoc, hρ (γ t) (hγ.2.2.1 ht)]

private def radialPrimitive (r : ℝ) : ℝ := 2 * Real.artanh r

private lemma radialPrimitive_deriv {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt radialPrimitive (2 / (1 - r ^ 2)) r := by
  have hp : 0 < 1 + r := by linarith [hr.1]
  have hm : 0 < 1 - r := by linarith [hr.2]
  have h₁ := (Real.hasDerivAt_log hp.ne').comp r ((hasDerivAt_id r).const_add 1)
  have h₂ := (Real.hasDerivAt_log hm.ne').comp r
    ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r))
  have h := h₁.sub h₂
  have hd : (1 + r)⁻¹ * 1 - (1 - r)⁻¹ * (0 - 1) = 2 / (1 - r ^ 2) := by
    have hh : 1 - r ^ 2 ≠ 0 := by nlinarith [mul_pos hp hm]
    field_simp
    ring
  rw [← hd]
  apply h.congr_of_eventuallyEq
  have he : ∀ᶠ s in 𝓝 r, s ∈ Ioo (-1 : ℝ) 1 := isOpen_Ioo.mem_nhds hr
  filter_upwards [he] with s hs
  have hp' : 1 + s ≠ 0 := by linarith [hs.1]
  have hm' : 1 - s ≠ 0 := by linarith [hs.2]
  simp only [radialPrimitive, Real.artanh_eq_half_log (Ioo_subset_Icc_self hs),
    Real.log_div hp' hm', Pi.sub_apply, Function.comp_apply]
  ring

private lemma continuousOn_path_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 γ t) :
    ContinuousOn (deriv γ) (Icc 0 1) :=
  fun t ht => ((hγ t ht).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt

private lemma phase_for_projection (b : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (u * b).re = ‖b‖ := by
  by_cases hb : b = 0
  · exact ⟨1, by simp, by simp [hb]⟩
  refine ⟨star b / (‖b‖ : ℂ), ?_, ?_⟩
  · simp [Complex.norm_real, norm_ne_zero_iff.mpr hb]
  · rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.ofReal_re, pow_two,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hb)]

private lemma disk_path_radial_lower {a b : ℂ} {γ : ℝ → ℂ}
    (hγ : IsSmoothPath 𝔻 a b γ) :
    radialPrimitive ‖b‖ - radialPrimitive ‖a‖ ≤ weightedLength diskDensity γ := by
  obtain ⟨u, hu, hub⟩ := phase_for_projection b
  let q : ℝ → ℂ := fun t => u * γ t
  let p : ℝ → ℝ := fun t => (q t).re
  have hp (t : ℝ) (ht : t ∈ Icc 0 1) : ContDiffAt ℝ 1 p t := by
    change ContDiffAt ℝ 1 (Complex.reCLM ∘ q) t
    exact Complex.reCLM.contDiff.contDiffAt.comp t (contDiffAt_const.mul (hγ.2.2.2 t ht))
  have hqnorm (t : ℝ) : ‖q t‖ = ‖γ t‖ := by simp [q, hu]
  have habs (t : ℝ) : |p t| ≤ ‖γ t‖ := by
    simpa only [p, hqnorm] using Complex.abs_re_le_norm (q t)
  have hpmem (t : ℝ) (ht : t ∈ Icc 0 1) : p t ∈ Ioo (-1 : ℝ) 1 :=
    abs_lt.mp ((habs t).trans_lt ((inDisk_iff _).mp (hγ.2.2.1 ht)))
  have hpc : ContinuousOn p (Icc 0 1) := fun t ht => (hp t ht).continuousAt.continuousWithinAt
  have hγc : ContinuousOn γ (Icc 0 1) :=
    fun t ht => (hγ.2.2.2 t ht).continuousAt.continuousWithinAt
  let integrand : ℝ → ℝ := fun t => 2 / (1 - p t ^ 2) * deriv p t
  have hint : IntervalIntegrable integrand volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    apply ContinuousOn.mul _ (continuousOn_path_deriv hp)
    exact continuousOn_const.div (continuousOn_const.sub (hpc.pow 2)) fun t ht => by
      have h := hpmem t ht
      nlinarith [mul_pos (show 0 < 1 + p t by linarith [h.1])
        (show 0 < 1 - p t by linarith [h.2])]
  have hlen : IntervalIntegrable (fun t => diskDensity (γ t) * ‖deriv γ t‖) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    apply ContinuousOn.mul _ (continuousOn_path_deriv hγ.2.2.2).norm
    exact continuousOn_const.div (continuousOn_const.sub (hγc.norm.pow 2))
      fun t ht => (disk_gap (hγ.2.2.1 ht)).ne'
  have hFTC : (∫ t in (0 : ℝ)..1, integrand t) =
      radialPrimitive (p 1) - radialPrimitive (p 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := radialPrimitive ∘ p) (fun t ht => ?_) hint
    rw [uIcc_of_le zero_le_one] at ht
    simpa [integrand, smul_eq_mul, mul_comm] using
      (radialPrimitive_deriv (hpmem t ht)).scomp t
        ((hp t ht).differentiableAt (by simp)).hasDerivAt
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint hlen (fun t ht => by
    have hγd := ((hγ.2.2.2 t ht).differentiableAt (by simp)).hasDerivAt.const_mul u
    have hpd : deriv p t = (u * deriv γ t).re :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hγd).deriv
    have hpn : deriv p t ≤ ‖deriv γ t‖ := by
      rw [hpd, ← show ‖u * deriv γ t‖ = ‖deriv γ t‖ by simp [hu]]
      exact Complex.re_le_norm _
    have hs : p t ^ 2 ≤ ‖γ t‖ ^ 2 := by
      rw [← sq_abs (p t)]
      gcongr
      exact habs t
    have hgap := disk_gap (hγ.2.2.1 ht)
    have hgap' : 0 < 1 - p t ^ 2 := by linarith
    dsimp [integrand, diskDensity]
    calc
      _ ≤ 2 / (1 - p t ^ 2) * ‖deriv γ t‖ :=
        mul_le_mul_of_nonneg_left hpn (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) hgap (by linarith)) (norm_nonneg _))
  have h0 : a ∈ 𝔻 := hγ.1 ▸ hγ.2.2.1 (by simp : (0 : ℝ) ∈ Icc 0 1)
  have hm : radialPrimitive (p 0) ≤ radialPrimitive ‖a‖ := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Real.artanh_le_artanh (hpmem 0 (by simp)).1 ((inDisk_iff _).mp h0) ?_
    simpa only [hγ.1] using (le_abs_self (p 0)).trans (habs 0)
  have h1 : p 1 = ‖b‖ := by change (u * γ 1).re = _; rw [hγ.2.1, hub]
  rw [hFTC, h1] at hmono
  exact (sub_le_sub_left hm _).trans hmono

private lemma radial_path (w : ℂ) (hw : w ∈ 𝔻) :
    IsSmoothPath 𝔻 0 w (fun t : ℝ => t • w) ∧
      weightedLength diskDensity (fun t : ℝ => t • w) = radialPrimitive ‖w‖ := by
  have hs : ContDiff ℝ 1 (fun t : ℝ => t • w) := contDiff_id.smul contDiff_const
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 1) : ‖t • w‖ = t * ‖w‖ := by
    simp [Real.norm_eq_abs, abs_of_nonneg ht.1]
  have hm (t : ℝ) (ht : t ∈ Icc 0 1) : t * ‖w‖ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [mul_nonneg ht.1 (norm_nonneg w)],
      (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt ((inDisk_iff _).mp hw)⟩
  refine ⟨⟨by simp, by simp, fun t ht => (inDisk_iff _).mpr (hnorm t ht ▸ (hm t ht).2),
    fun _ _ => hs.contDiffAt⟩, ?_⟩
  have hder (t : ℝ) : HasDerivAt (fun t : ℝ => t • w) w t := by
    simpa using (hasDerivAt_id t).smul_const w
  unfold weightedLength
  rw [← show radialPrimitive (1 * ‖w‖) - radialPrimitive (0 * ‖w‖) = radialPrimitive ‖w‖ by
    simp [radialPrimitive]]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => radialPrimitive (t * ‖w‖))
  · intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change HasDerivAt _ (diskDensity (t • w) * ‖deriv (fun t : ℝ => t • w) t‖) t
    rw [(hder t).deriv, diskDensity, hnorm t ht]
    have hd := (radialPrimitive_deriv (hm t ht)).comp t ((hasDerivAt_id t).mul_const ‖w‖)
    rwa [one_mul] at hd
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    apply ContinuousOn.mul _ (continuousOn_path_deriv (fun _ _ => hs.contDiffAt)).norm
    apply continuousOn_const.div (continuousOn_const.sub (hs.continuous.continuousOn.norm.pow 2))
    intro t ht
    change 1 - ‖t • w‖ ^ 2 ≠ 0
    rw [hnorm t ht]
    have h := hm t ht
    nlinarith [mul_pos (show 0 < 1 + t * ‖w‖ by linarith [h.1])
      (show 0 < 1 - t * ‖w‖ by linarith [h.2])]

theorem diskDistance_pathLength_conditional : SchwarzSpec.diskDistance_pathLength_type := by
  intro a ha b hb
  obtain ⟨hp, hpa, hia⟩ := diskAutomorphism_normalized_conditional a ha
  have hpauto : IsBiholomorphism 𝔻 𝔻 (DiskPhi a) := ⟨_, hp⟩
  have hiauto : IsBiholomorphism 𝔻 𝔻 (DiskPhiInv a) :=
    ⟨_, hp.2.1, hp.1, hp.2.2.2.1, hp.2.2.1, hp.2.2.2.2.2, hp.2.2.2.2.1⟩
  obtain ⟨hr, hl⟩ := radial_path (DiskPhi a b) (hp.2.2.1 hb)
  constructor
  · refine ⟨DiskPhiInv a ∘ (fun t : ℝ => t • DiskPhi a b), ?_, ?_⟩
    · simpa only [hia, hp.2.2.2.2.1 hb] using smoothPath_comp hr hp.2.1 hp.2.2.2.1
    · rw [weightedLength_comp hr hp.2.1 (fun _ hz => diskAutomorphism_density hiauto hz), hl]
      rfl
  · rintro L ⟨γ, hγ, rfl⟩
    have h := disk_path_radial_lower (smoothPath_comp hγ hp.1 hp.2.2.1)
    rw [hpa, norm_zero, show radialPrimitive 0 = 0 by simp [radialPrimitive], sub_zero,
      weightedLength_comp hγ hp.1 (fun _ hz => diskAutomorphism_density hpauto hz)] at h
    exact h

private lemma diskDistance_triangle {a b c : ℂ} (ha : a ∈ 𝔻) (hb : b ∈ 𝔻) (hc : c ∈ 𝔻) :
    diskDistance a c ≤ diskDistance a b + diskDistance b c := by
  obtain ⟨γ, hγ, hlen⟩ := (diskDistance_pathLength_conditional b hb c hc).1
  have hp := (diskAutomorphism_normalized_conditional a ha).1
  have h := disk_path_radial_lower (smoothPath_comp hγ hp.1 hp.2.2.1)
  rw [weightedLength_comp hγ hp.1
    (fun _ hz => diskAutomorphism_density ⟨_, hp⟩ hz), hlen] at h
  exact sub_le_iff_le_add'.mp h

private lemma diskDistance_self (a : ℂ) : diskDistance a a = 0 := by
  simp [diskDistance, DiskPhi]

private lemma diskDistance_comm (a b : ℂ) : diskDistance a b = diskDistance b a := by
  unfold diskDistance DiskPhi
  rw [norm_div, norm_div, norm_sub_rev b a]
  have h : star (1 - star a * b) = 1 - star b * a := by
    simp [mul_comm]
  rw [← h, norm_star]

private lemma euclidean_le_diskDistance {a b : ℂ} (ha : a ∈ 𝔻) (hb : b ∈ 𝔻) :
    dist a b ≤ diskDistance a b := by
  have hnorm := (norm_in_artanh (phi_maps ha hb)).2
  have h₁ : ‖1 - star a * b‖ ≤ 2 := calc
    _ ≤ ‖(1 : ℂ)‖ + ‖star a * b‖ := norm_sub_le _ _
    _ ≤ 2 := by
      rw [norm_one, norm_mul, norm_star]
      have h := (mul_le_of_le_one_left (norm_nonneg b) (inDisk_iff a |>.mp ha).le).trans
        (inDisk_iff b |>.mp hb).le
      linarith
  have h₂ : ‖b - a‖ ≤ 2 * ‖DiskPhi a b‖ := by
    rw [DiskPhi, norm_div, mul_div_assoc', le_div_iff₀
      (norm_pos_iff.mpr (D12Complex.DiskAutomorphisms.denominator_ne_zero a ha b hb))]
    simpa only [mul_comm (2 : ℝ) ‖b - a‖] using mul_le_mul_of_nonneg_left h₁ (norm_nonneg (b - a))
  rw [dist_comm a b, dist_eq_norm b a]
  apply h₂.trans
  have hmono : MonotoneOn (fun r : ℝ => radialPrimitive r - 2 * r) (Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico ..)
    · intro x hx
      have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      exact ((radialPrimitive_deriv hx').sub ((hasDerivAt_id x).const_mul 2)).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      intro x hx
      have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      exact ((radialPrimitive_deriv hx').sub ((hasDerivAt_id x).const_mul 2)).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro x hx
      have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      have hd : HasDerivAt (fun r => radialPrimitive r - 2 * r) (2 / (1 - x ^ 2) - 2 * 1) x :=
        (radialPrimitive_deriv hx').sub ((hasDerivAt_id x).const_mul 2)
      rw [hd.deriv]
      simp only [mul_one, sub_nonneg]
      have hg : 0 < 1 - x ^ 2 := by
        nlinarith [mul_pos (show 0 < 1 + x by linarith [hx.1])
          (show 0 < 1 - x by linarith [hx.2])]
      rw [le_div_iff₀ hg]
      nlinarith
  have h := hmono (by simp : (0 : ℝ) ∈ Ico 0 1)
    (show ‖DiskPhi a b‖ ∈ Ico 0 1 from ⟨norm_nonneg _, hnorm⟩) (norm_nonneg (DiskPhi a b))
  simpa [radialPrimitive, diskDistance, sub_nonneg] using h

private lemma diskDistance_continuousAt (a b : 𝔻) :
    ContinuousAt (fun z : 𝔻 => diskDistance a z) b := by
  have hp := (diskAutomorphism_normalized_conditional a a.property).1
  have h : ContinuousAt (fun z : 𝔻 => ‖DiskPhi a z‖) b :=
    ((hp.1.2 b b.property).continuousAt.comp continuous_subtype_val.continuousAt).norm
  have hc := (radialPrimitive_deriv (norm_in_artanh (hp.2.2.1 b.property))).continuousAt
  exact ContinuousAt.comp (g := radialPrimitive) (f := fun z : 𝔻 => ‖DiskPhi a z‖) hc h

private lemma diskDistance_open (s : Set 𝔻) :
    IsOpen s ↔ ∀ a ∈ s, ∃ ε > (0 : ℝ), ∀ b : 𝔻, diskDistance a b < ε → b ∈ s := by
  constructor
  · intro hs a ha
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs a ha
    refine ⟨ε, hε, fun b hb => hball ?_⟩
    rw [mem_ball, dist_comm b a]
    exact (euclidean_le_diskDistance a.property b.property).trans_lt hb
  · intro h
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    obtain ⟨ε, hε, hb⟩ := h a ha
    have ht := diskDistance_continuousAt a a
    have he : ∀ᶠ b : 𝔻 in 𝓝 a, diskDistance a b < ε :=
      ht.tendsto.eventually_lt_const (by rwa [diskDistance_self])
    exact he.mono hb

@[instance_reducible] private def diskMetric : MetricSpace 𝔻 :=
  MetricSpace.ofDistTopology (fun a b : 𝔻 => diskDistance a b)
    (fun a => diskDistance_self a)
    (fun a b => diskDistance_comm a b)
    (fun a b c => diskDistance_triangle a.property b.property c.property)
    diskDistance_open
    (fun a b h => Subtype.ext (dist_le_zero.mp (h ▸ euclidean_le_diskDistance a.property b.property)))

private lemma diskCauchy_limit (v : ℕ → 𝔻) (hv : @CauchySeq 𝔻 ℕ diskMetric.toUniformSpace
    Nat.instPreorder v) : ∃ a : 𝔻, Tendsto v atTop (𝓝 a) := by
  have hc : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, diskDistance (v n) (v m) < ε := by
    exact (@Metric.cauchySeq_iff 𝔻 ℕ diskMetric.toPseudoMetricSpace _ _ v).mp hv
  have he : CauchySeq (fun n => (v n : ℂ)) := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun n hn m hm =>
      (euclidean_le_diskDistance (v n).property (v m).property).trans_lt (hN n hn m hm)⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete he
  obtain ⟨N, hN⟩ := hc 1 zero_lt_one
  let R := (diskDistance 0 (v N) + 1) / 2
  have hbound : ∀ᶠ n in atTop, ‖(v n : ℂ)‖ ≤ Real.tanh R := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have ht := diskDistance_triangle zero_mem_disk (v N).property (v n).property
    have hlt : diskDistance 0 (v n) < diskDistance 0 (v N) + 1 :=
      ht.trans_lt (add_lt_add_right (hN N le_rfl n hn) _)
    rw [diskDistance_zero] at hlt
    refine (Real.artanh_le_artanh_iff (norm_in_artanh (v n).property)
      ⟨Real.neg_one_lt_tanh R, Real.tanh_lt_one R⟩).mp ?_
    rw [Real.artanh_tanh]
    dsimp [R]
    linarith
  have hz' : ‖z‖ ≤ Real.tanh R := le_of_tendsto hz.norm hbound
  exact ⟨⟨z, (inDisk_iff _).mpr (hz'.trans_lt (Real.tanh_lt_one R))⟩,
    tendsto_subtype_rng.mpr hz⟩

theorem diskDistance_complete_conditional : SchwarzSpec.diskDistance_complete_type := by
  refine ⟨diskMetric, fun _ _ => rfl, rfl, ?_⟩
  exact @Metric.complete_of_cauchySeq_tendsto 𝔻 diskMetric.toPseudoMetricSpace diskCauchy_limit

open SchwarzSpec (orientedHalfPlane halfPlaneDensity halfPlaneToDisk halfPlaneFromDisk
  halfPlaneDistance)
open D12Complex (cayley cayleyInverse)
open D12Complex.ElementaryMaps (cayley_denominator cayley_biholomorphicPair)

private lemma orientedHalfPlane_pair (o u : ℂ) (hu : u ≠ 0) :
    BiholomorphicPair (orientedHalfPlane o u) 𝔻
      (halfPlaneToDisk o u) (halfPlaneFromDisk o u) := by
  let F : ℂ → ℂ := fun z => u * (z - o)
  let G : ℂ → ℂ := fun z => o + u⁻¹ * z
  have hm : MapsTo F (orientedHalfPlane o u) D12Complex.upperHalfPlane := fun _ hz => hz
  have hGF (z : ℂ) : G (F z) = z := by simp [G, F, hu]
  have hFG (z : ℂ) : F (G z) = z := by simp [G, F, hu]
  have hp := cayley_biholomorphicPair
  have hmap : MapsTo (halfPlaneToDisk o u) (orientedHalfPlane o u) 𝔻 :=
    fun _ hz => (inDisk_iff _).mpr (hp.2.2.1 (hm hz))
  have hback : MapsTo (halfPlaneFromDisk o u) 𝔻 (orientedHalfPlane o u) := by
    intro w hw
    change 0 < (F (G (cayleyInverse w))).im
    rw [hFG]
    exact hp.2.2.2.1 ((inDisk_iff _).mp hw)
  have hF (z : ℂ) : DifferentiableAt ℂ F z := (differentiableAt_id.sub_const o).const_mul u
  have hG (z : ℂ) : DifferentiableAt ℂ G z := (differentiableAt_id.const_mul u⁻¹).const_add o
  refine ⟨⟨?_, fun z hz => (hp.1.2 (F z) (hm hz)).comp z (hF z)⟩,
    ⟨isOpen_ball, fun w hw => (hG _).comp w (hp.2.1.2 w ((inDisk_iff _).mp hw))⟩,
    hmap, hback, ?_, ?_⟩
  · exact isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_const.mul
      (continuous_id.sub continuous_const)))
  · intro z hz
    change G (cayleyInverse (cayley (F z))) = z
    rw [hp.2.2.2.2.1 (hm hz), hGF]
  · intro w hw
    change cayley (F (G (cayleyInverse w))) = w
    rw [hFG]
    exact hp.2.2.2.2.2 ((inDisk_iff _).mp hw)

private lemma cayley_density {w : ℂ} (hw : w ∈ D12Complex.upperHalfPlane) :
    diskDensity (cayley w) * ‖deriv cayley w‖ = 1 / w.im := by
  have hden := cayley_denominator hw
  have hder : HasDerivAt cayley (2 * Complex.I / (w + Complex.I) ^ 2) w := by
    have h := ((hasDerivAt_id w).sub_const Complex.I).div
      ((hasDerivAt_id w).add_const Complex.I) hden
    convert h using 1 <;> first | rfl | (dsimp; ring)
  have hgap : ‖w + Complex.I‖ ^ 2 - ‖w - Complex.I‖ ^ 2 = 4 * w.im := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.I_re, add_zero, Complex.sub_re, sub_zero,
      Complex.add_im, Complex.I_im, Complex.sub_im]
    ring
  have hn : ‖w + Complex.I‖ ≠ 0 := norm_ne_zero_iff.mpr hden
  have hi : w.im ≠ 0 := (show 0 < w.im from hw).ne'
  have hc : 1 - ‖cayley w‖ ^ 2 = (4 * w.im) / ‖w + Complex.I‖ ^ 2 := by
    change 1 - ‖(w - Complex.I) / (w + Complex.I)‖ ^ 2 = _
    rw [norm_div, div_pow, ← hgap]
    field_simp
  rw [diskDensity, hder.deriv, norm_div, norm_mul, norm_pow, Complex.norm_I, mul_one,
    show ‖(2 : ℂ)‖ = 2 by norm_num, hc]
  field_simp
  ring

private lemma orientedHalfPlane_density {o u z : ℂ} (hu : ‖u‖ = 1)
    (hz : z ∈ orientedHalfPlane o u) :
    diskDensity (halfPlaneToDisk o u z) * ‖deriv (halfPlaneToDisk o u) z‖ =
      halfPlaneDensity o u z := by
  let F : ℂ → ℂ := fun w => u * (w - o)
  have hF : HasDerivAt F u z := by
    simpa using ((hasDerivAt_id z).sub_const o).const_mul u
  have hw : F z ∈ D12Complex.upperHalfPlane := hz
  have h := ((cayley_biholomorphicPair.1.2 _ hw).hasDerivAt.comp z hF).deriv
  change deriv (halfPlaneToDisk o u) z = _ at h
  rw [h, norm_mul, hu, mul_one]
  exact cayley_density hw

private lemma halfPlane_edge_dist {o u z : ℂ} (hu : ‖u‖ = 1)
    (hz : z ∈ orientedHalfPlane o u) :
    infDist z {w : ℂ | (u * (w - o)).im = 0} = (u * (z - o)).im := by
  let h : ℝ := (u * (z - o)).im
  let w : ℂ := z - u⁻¹ * ((h : ℂ) * Complex.I)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hw : w ∈ {w : ℂ | (u * (w - o)).im = 0} := by
    change (u * (w - o)).im = 0
    have he : u * (w - o) = u * (z - o) - (h : ℂ) * Complex.I := by
      dsimp [w]
      rw [sub_right_comm, mul_sub, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    rw [he, Complex.sub_im]
    simp [h]
  have hh : 0 < h := hz
  have hdist : dist z w = h := by
    rw [dist_eq_norm]
    simp [w, hu, Complex.norm_real, abs_of_pos hh]
  apply le_antisymm ((Metric.infDist_le_dist_of_mem hw).trans_eq hdist)
  by_contra! hlt
  obtain ⟨v, hv, hvd⟩ := (Metric.infDist_lt_iff ⟨w, hw⟩).mp hlt
  change (u * (v - o)).im = 0 at hv
  have he : (u * (z - v)).im = h := by
    rw [show u * (z - v) = u * (z - o) - u * (v - o) by ring, Complex.sub_im, hv, sub_zero]
  have hle := Complex.abs_im_le_norm (u * (z - v))
  rw [he, abs_of_pos hh, norm_mul, hu, one_mul, ← dist_eq_norm] at hle
  exact (not_lt_of_ge hle) hvd

private lemma inverse_density {U V : Set ℂ} {f g : ℂ → ℂ} {ρ σ : ℂ → ℝ}
    (hf : BiholomorphicPair U V f g)
    (hρ : ∀ z ∈ U, σ (f z) * ‖deriv f z‖ = ρ z) :
    ∀ w ∈ V, ρ (g w) * ‖deriv g w‖ = σ w := by
  intro w hw
  have hfg : f ∘ g =ᶠ[𝓝 w] id :=
    (show ∀ᶠ v in 𝓝 w, v ∈ V from hf.2.1.1.mem_nhds hw).mono fun v hv =>
      hf.2.2.2.2.2 hv
  have hd := ((hf.1.2 _ (hf.2.2.2.1 hw)).hasDerivAt.comp w
    (hf.2.1.2 w hw).hasDerivAt).deriv
  rw [hfg.deriv_eq, deriv_id] at hd
  have hn : ‖deriv f (g w)‖ * ‖deriv g w‖ = 1 := by
    rw [← norm_mul, ← hd, norm_one]
  rw [← hρ _ (hf.2.2.2.1 hw), hf.2.2.2.2.2 hw, mul_assoc, hn, mul_one]

private lemma halfPlane_pathLength (o u : ℂ)
    (hp : BiholomorphicPair (orientedHalfPlane o u) 𝔻
      (halfPlaneToDisk o u) (halfPlaneFromDisk o u))
    (hu : ‖u‖ = 1) {a b : ℂ} (ha : a ∈ orientedHalfPlane o u)
    (hb : b ∈ orientedHalfPlane o u) :
    IsLeast {L : ℝ | ∃ γ, IsSmoothPath (orientedHalfPlane o u) a b γ ∧
      weightedLength (halfPlaneDensity o u) γ = L} (halfPlaneDistance o u a b) := by
  have h := diskDistance_pathLength_conditional _ (hp.2.2.1 ha) _ (hp.2.2.1 hb)
  have hρ := fun z hz => orientedHalfPlane_density (o := o) (u := u) (z := z) hu hz
  constructor
  · obtain ⟨γ, hγ, hL⟩ := h.1
    refine ⟨halfPlaneFromDisk o u ∘ γ, ?_, ?_⟩
    · simpa only [hp.2.2.2.2.1 ha, hp.2.2.2.2.1 hb] using
        smoothPath_comp hγ hp.2.1 hp.2.2.2.1
    · rw [weightedLength_comp hγ hp.2.1 (inverse_density hp hρ)]
      exact hL
  · rintro L ⟨γ, hγ, rfl⟩
    exact h.2 ⟨_, smoothPath_comp hγ hp.1 hp.2.2.1, weightedLength_comp hγ hp.1 hρ⟩

private def halfPlaneHomeomorph (o u : ℂ)
    (hp : BiholomorphicPair (orientedHalfPlane o u) 𝔻
      (halfPlaneToDisk o u) (halfPlaneFromDisk o u)) :
    orientedHalfPlane o u ≃ₜ 𝔻 where
  toFun z := ⟨halfPlaneToDisk o u z, hp.2.2.1 z.property⟩
  invFun z := ⟨halfPlaneFromDisk o u z, hp.2.2.2.1 z.property⟩
  left_inv z := Subtype.ext (hp.2.2.2.2.1 z.property)
  right_inv z := Subtype.ext (hp.2.2.2.2.2 z.property)
  continuous_toFun := Continuous.subtype_mk
    (continuousOn_iff_continuous_domRestrict.mp fun z hz => (hp.1.2 z hz).continuousAt.continuousWithinAt) _
  continuous_invFun := Continuous.subtype_mk
    (continuousOn_iff_continuous_domRestrict.mp fun z hz => (hp.2.1.2 z hz).continuousAt.continuousWithinAt) _

private lemma halfPlane_complete (o u : ℂ)
    (hp : BiholomorphicPair (orientedHalfPlane o u) 𝔻
      (halfPlaneToDisk o u) (halfPlaneFromDisk o u)) :
    SchwarzSpec.IsCompleteDomainMetric (orientedHalfPlane o u) (halfPlaneDistance o u) := by
  let e := halfPlaneHomeomorph o u hp
  let m := MetricSpace.induced e e.injective diskMetric
  have ht : (inferInstance : TopologicalSpace (orientedHalfPlane o u)) =
      m.toUniformSpace.toTopologicalSpace := e.induced_eq.symm
  let m' := m.replaceTopology ht
  refine ⟨m', fun _ _ => rfl, rfl, ?_⟩
  apply @Metric.complete_of_cauchySeq_tendsto _ m'.toPseudoMetricSpace
  intro v hv
  have hcv : @CauchySeq 𝔻 ℕ diskMetric.toUniformSpace Nat.instPreorder (e ∘ v) := by
    apply (@Metric.cauchySeq_iff 𝔻 ℕ diskMetric.toPseudoMetricSpace _ _ (e ∘ v)).mpr
    exact (@Metric.cauchySeq_iff (orientedHalfPlane o u) ℕ m'.toPseudoMetricSpace _ _ v).mp hv
  obtain ⟨w, hw⟩ := diskCauchy_limit (e ∘ v) hcv
  have hlim := (e.symm.continuous.tendsto w).comp hw
  exact ⟨e.symm w, hlim.congr' (Eventually.of_forall fun n => e.symm_apply_apply (v n))⟩

theorem halfPlaneMetric_conditional : SchwarzSpec.halfPlaneMetric_type := by
  intro o u hu
  have hne : u ≠ 0 := by rintro rfl; simp at hu
  have hp := orientedHalfPlane_pair o u hne
  refine ⟨hp, fun z hz => ⟨?_, orientedHalfPlane_density hu hz⟩,
    fun a ha b hb => halfPlane_pathLength o u hp hu ha hb, halfPlane_complete o u hp⟩
  rw [halfPlane_edge_dist hu hz, halfPlaneDensity, one_div]

open SchwarzSpec (PiecewiseSmoothLength)

private lemma piecewise_path_minimum {U : Set ℂ} {ρ : ℂ → ℝ} {d : ℂ → ℂ → ℝ}
    (hself : ∀ a ∈ U, d a a = 0)
    (htriangle : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, d a c ≤ d a b + d b c)
    (hsmooth : ∀ a ∈ U, ∀ b ∈ U,
      IsLeast {L | ∃ γ, IsSmoothPath U a b γ ∧ weightedLength ρ γ = L} (d a b))
    {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    IsLeast {L | PiecewiseSmoothLength U ρ a b L} (d a b) := by
  constructor
  · obtain ⟨γ, hγ, hL⟩ := (hsmooth a ha b hb).1
    change PiecewiseSmoothLength U ρ a b (d a b)
    rw [← hL, ← add_zero (weightedLength ρ γ)]
    exact .cons hγ (.nil hb)
  · intro L hL
    change PiecewiseSmoothLength U ρ a b L at hL
    clear ha hb
    have hend {x y : ℂ} {l : ℝ} (h : PiecewiseSmoothLength U ρ x y l) : y ∈ U := by
      induction h with
      | nil h => exact h
      | cons _ _ ih => exact ih
    induction hL with
    | nil ha => exact (hself _ ha).le
    | @cons a b c γ L hγ hrest ih =>
      have ha : a ∈ U := hγ.1 ▸ hγ.2.2.1 (by simp : (0 : ℝ) ∈ Icc 0 1)
      have hb : b ∈ U := hγ.2.1 ▸ hγ.2.2.1 (by simp : (1 : ℝ) ∈ Icc 0 1)
      have hc : c ∈ U := hend hrest
      exact (htriangle a ha b hb c hc).trans
        (add_le_add ((hsmooth a ha b hb).2 ⟨γ, hγ, rfl⟩) ih)

theorem diskDistance_piecewisePathLength_conditional :
    SchwarzSpec.diskDistance_piecewisePathLength_type :=
  fun _ ha _ hb => piecewise_path_minimum (fun a _ => diskDistance_self a)
    (fun _ ha _ hb _ hc => diskDistance_triangle ha hb hc)
    diskDistance_pathLength_conditional ha hb

theorem halfPlaneDistance_piecewisePathLength_conditional :
    SchwarzSpec.halfPlaneDistance_piecewisePathLength_type := by
  intro o u hu a ha b hb
  have h := halfPlaneMetric_conditional o u hu
  exact piecewise_path_minimum (d := halfPlaneDistance o u) (U := orientedHalfPlane o u)
    (fun z _ => diskDistance_self (halfPlaneToDisk o u z))
    (fun _ h₁ _ h₂ _ h₃ => diskDistance_triangle (h.1.2.2.1 h₁) (h.1.2.2.1 h₂) (h.1.2.2.1 h₃))
    h.2.2.1 ha hb

end YeChenII

theorem _root_.«YeChenII».«diskAutomorphism_classification» : _root_.«YeChenII».«SchwarzSpec».«diskAutomorphism_classification_type» :=
  @_root_.«YeChenII».«diskAutomorphism_classification_conditional»
theorem _root_.«YeChenII».«diskAutomorphism_fix_zero» : _root_.«YeChenII».«SchwarzSpec».«diskAutomorphism_fix_zero_type» :=
  @_root_.«YeChenII».«diskAutomorphism_fix_zero_conditional»
theorem _root_.«YeChenII».«diskAutomorphism_normalized» : _root_.«YeChenII».«SchwarzSpec».«diskAutomorphism_normalized_type» :=
  @_root_.«YeChenII».«diskAutomorphism_normalized_conditional»
noncomputable def _root_.«YeChenII».«diskDensity» : _root_.«YeChenII».«SchwarzSpec».«diskDensity_type» :=
  @_root_.«YeChenII».«diskDensity_conditional»
noncomputable def _root_.«YeChenII».«diskDistance» : _root_.«YeChenII».«SchwarzSpec».«diskDistance_type» :=
  @_root_.«YeChenII».«diskDistance_conditional»
theorem _root_.«YeChenII».«diskDistance_complete» : _root_.«YeChenII».«SchwarzSpec».«diskDistance_complete_type» :=
  @_root_.«YeChenII».«diskDistance_complete_conditional»
theorem _root_.«YeChenII».«diskDistance_pathLength» : _root_.«YeChenII».«SchwarzSpec».«diskDistance_pathLength_type» :=
  @_root_.«YeChenII».«diskDistance_pathLength_conditional»
theorem _root_.«YeChenII».«diskDistance_piecewisePathLength» : _root_.«YeChenII».«SchwarzSpec».«diskDistance_piecewisePathLength_type» :=
  @_root_.«YeChenII».«diskDistance_piecewisePathLength_conditional»
theorem _root_.«YeChenII».«diskSchwarzPick» : _root_.«YeChenII».«SchwarzSpec».«diskSchwarzPick_type» :=
  @_root_.«YeChenII».«diskSchwarzPick_conditional»
theorem _root_.«YeChenII».«diskSchwarzPick_eq_iff» : _root_.«YeChenII».«SchwarzSpec».«diskSchwarzPick_eq_iff_type» :=
  @_root_.«YeChenII».«diskSchwarzPick_eq_iff_conditional»
theorem _root_.«YeChenII».«halfPlaneDistance_piecewisePathLength» : _root_.«YeChenII».«SchwarzSpec».«halfPlaneDistance_piecewisePathLength_type» :=
  @_root_.«YeChenII».«halfPlaneDistance_piecewisePathLength_conditional»
theorem _root_.«YeChenII».«halfPlaneMetric» : _root_.«YeChenII».«SchwarzSpec».«halfPlaneMetric_type» :=
  @_root_.«YeChenII».«halfPlaneMetric_conditional»
