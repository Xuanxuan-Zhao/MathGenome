import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtFlowBounds
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.DiskCauchyDerivatives
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace YeChenII

open RtFlowDataSpec (FlowDomain DiskFlowInput CylinderFlowInput)
open RtCylDataSpec
open DiskSpec (disk unitDisk unitCircle planeArea HolomorphicOn)
open D12Complex.DiskCauchyDerivatives (disk_cauchy_estimate)

abbrev flowCollar := RtFlowBoundsSpec.flowCollar
abbrev displacementCapIntegral := RtFlowBoundsSpec.displacementCapIntegral
abbrev FlowBounds := @RtFlowBoundsSpec.FlowBounds

private theorem im_dist_le (z w : ℂ) : dist z.im w.im ≤ dist z w := by
  simpa [Complex.dist_eq, Real.dist_eq] using Complex.abs_im_le_norm (z - w)

theorem flowDerivativeWeightComparison :
    RtFlowBoundsSpec.flowDerivativeWeightComparison_type := by
  intro D z w R hzw
  have hR : 0 ≤ R := dist_nonneg.trans hzw
  cases D with
  | disk =>
    simp only [FlowDomain.derivativeWeight, mul_one]
    exact ⟨zero_lt_one, le_rfl, by nlinarith⟩
  | cylinder C =>
    let a := infDist z.im (FlowDomain.cylinder C).capHeights
    let b := infDist w.im (FlowDomain.cylinder C).capHeights
    have ha : 0 ≤ a := infDist_nonneg
    have hb : 0 ≤ b := infDist_nonneg
    have hab : b ≤ a + R := infDist_le_infDist_add_dist.trans
      (add_le_add_right ((im_dist_le w z).trans (dist_comm z w ▸ hzw)) _)
    have hpos : 0 < (1 + a)^2 := by positivity
    have hbpos : 0 < (1 + b)^2 := by positivity
    change 0 < ((1+a)^2)⁻¹ ∧ ((1+a)^2)⁻¹ ≤ 1 ∧
      ((1+a)^2)⁻¹ ≤ (1+R)^2 * ((1+b)^2)⁻¹
    refine ⟨inv_pos.mpr hpos, (inv_le_one₀ hpos).2 (by nlinarith), ?_⟩
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ hpos hbpos, one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2

private theorem holomorphic_displacement {U : Set ℂ} {Δ : ℂ → ℂ}
    (h : HolomorphicOn U (fun z => z + Δ z)) : HolomorphicOn U Δ := by
  refine ⟨h.1, fun z hz => ?_⟩
  have hd := (h.2 z hz).sub (differentiableAt_id (𝕜 := ℂ) (x := z))
  simpa using hd

private theorem displacement_estimates {U : Set ℂ} {Δ : ℂ → ℂ} {τ p : ℝ} {z : ℂ}
    (hΔ : HolomorphicOn U Δ) (hb : ∀ w ∈ U, ‖Δ w‖ ≤ 2 * τ)
    (hτ : 0 ≤ τ) (hp : 1 ≤ p) (hz : closedBall z (p / 4) ⊆ U) :
    ‖Δ z‖ + ‖deriv Δ z‖ ≤ 1000 * τ ∧
    ‖iteratedDeriv 2 Δ z‖ + ‖iteratedDeriv 3 Δ z‖ ≤ 1000 * τ * (p^2)⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < p / 4 := by positivity
  have he := disk_cauchy_estimate z (p / 4) U Δ (2 * τ) hr hΔ hz
    (fun w hw => hb w (hz (sphere_subset_closedBall hw)))
  have h0 := hb z (hz (mem_closedBall_self hr.le))
  have h1 : ‖deriv Δ z‖ ≤ 1 * (2 * τ) / (p / 4)^1 := by
    simpa using he 1
  have h1' : ‖deriv Δ z‖ ≤ 8 * τ := by
    rw [pow_one, le_div_iff₀ hr] at h1
    have := mul_nonneg (norm_nonneg (deriv Δ z)) (sub_nonneg.mpr hp)
    nlinarith
  have h2 := he 2
  have h3 := he 3
  norm_num [Nat.factorial] at h2 h3
  rw [le_div_iff₀ (by positivity : 0 < (p / 4)^2)] at h2
  rw [le_div_iff₀ (by positivity : 0 < (p / 4)^3)] at h3
  have h3' : ‖iteratedDeriv 3 Δ z‖ * p^2 ≤ 768 * τ := by
    have := mul_nonneg (mul_nonneg (norm_nonneg (iteratedDeriv 3 Δ z)) (sq_nonneg p))
      (sub_nonneg.mpr hp)
    nlinarith
  refine ⟨by linarith, ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < p^2), add_mul]
  nlinarith

private theorem disk_cap_norm (W Δ : ℂ → ℂ) (t : ℝ) :
    ‖(FlowDomain.disk W Δ).capLift none t‖ = 1 := by
  simp [FlowDomain.capLift, Complex.norm_exp, Complex.mul_re]

private theorem disk_cap_speed (W Δ : ℂ → ℂ) (t : ℝ) :
    ‖deriv ((FlowDomain.disk W Δ).capLift none) t‖ = 2 * Real.pi := by
  let a : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hd := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a).cexp
  change ‖deriv (fun t : ℝ => Complex.exp (a * (t : ℂ))) t‖ = _
  have hd' := hd.deriv
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at hd'
  rw [hd']
  have he : ‖Complex.exp (a * (t : ℂ))‖ = 1 := disk_cap_norm W Δ t
  simp [he, a, abs_of_pos Real.pi_pos]

private theorem cylinder_cap_speed (C : CylinderData) (s : CylinderEnd) (t : ℝ) :
    ‖deriv ((FlowDomain.cylinder C).capLift (some s)) t‖ = 1 := by
  have hd := (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((C.capHeight s : ℂ) * Complex.I)
  change ‖deriv (fun t : ℝ => (t : ℂ) + (C.capHeight s : ℂ) * Complex.I) t‖ = 1
  have hd' := hd.deriv
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one] at hd'
  rw [hd']
  simp

private theorem cap_integral_bound {D : FlowDomain} {c : Option CylinderEnd}
    {η m speed : ℝ} (hη : 0 ≤ η) (hm : 0 < m) (_hs : 0 ≤ speed)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖D.Δ (D.capLift c t)‖)
    (hSpeed : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (D.capLift c) t‖ ≤ speed) :
    |displacementCapIntegral D η c| ≤ (η / m) * speed := by
  change ‖∫ t : ℝ in (0 : ℝ)..1, η / ‖D.Δ (D.capLift c t)‖ * ‖deriv (D.capLift c) t‖‖ ≤ _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := (η / m) * speed)
    (f := fun t => η / ‖D.Δ (D.capLift c t)‖ * ‖deriv (D.capLift c) t‖) (by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 :=
        Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using ht)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (div_le_div_of_nonneg_left hη hm (hb t ht')) (hSpeed t ht')
        (norm_nonneg _) (div_nonneg hη hm.le))

private theorem cap_integrable {D : FlowDomain} {c : Option CylinderEnd}
    {η m speed : ℝ} (hm : 0 < m)
    (hΔ : HolomorphicOn D.displacementDomain D.Δ)
    (hγ : Continuous (D.capLift c))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, D.capLift c t ∈ D.displacementDomain)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖D.Δ (D.capLift c t)‖)
    (hs : ∀ t, ‖deriv (D.capLift c) t‖ = speed) :
    IntervalIntegrable (fun t => η / ‖D.Δ (D.capLift c t)‖ * ‖deriv (D.capLift c) t‖)
      volume 0 1 := by
  simp only [hs]
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  have hd : ContinuousOn D.Δ D.displacementDomain :=
    fun z hz => (hΔ.2 z hz).continuousAt.continuousWithinAt
  have hnorm := (hd.comp hγ.continuousOn hmem).norm
  exact (continuousOn_const.div hnorm (fun t ht => (hm.trans_le (hb t ht)).ne')).mul
    continuousOn_const

private theorem disk_cap_min_le (W Δ : ℂ → ℂ) (t : ℝ) :
    RtFlowDataSpec.diskFlowCapMinimum Δ ≤ ‖Δ ((FlowDomain.disk W Δ).capLift none t)‖ := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact norm_nonneg _⟩
  · refine ⟨_, ?_, rfl⟩
    unfold unitCircle unitDisk disk
    rw [frontier_ball _ one_ne_zero]
    exact mem_sphere_zero_iff_norm.mpr (disk_cap_norm W Δ t)

private theorem disk_ball_subset {W Δ : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ flowCollar (.disk W Δ)) :
    closedBall z (1 / 4) ⊆ (FlowDomain.disk W Δ).displacementDomain := by
  intro w hw
  change dist z (0 : ℂ) < 5 / 4 at hz
  change dist w (0 : ℂ) < 3 / 2
  have := dist_triangle w z (0 : ℂ)
  have := mem_closedBall.mp hw
  linarith

theorem diskFlowBounds : RtFlowBoundsSpec.diskFlowBounds_type := by
  intro ι l f h W Δ η H
  rcases H with ⟨⟨hη, _⟩, hdata, hτ, hm, hsmall⟩
  refine ⟨?_, hτ, ?_⟩
  · intro ε hε
    have hc : 0 < ε / (4 * Real.pi) := by positivity
    filter_upwards [hη, hm, hsmall.def hc] with i hiη him hi
    intro c hc'
    have he : c = none := by simpa [FlowDomain.capIndices] using hc'
    subst c
    rw [Real.norm_eq_abs, abs_of_pos hiη, Real.norm_eq_abs, abs_of_pos him] at hi
    have hratio : η i / RtFlowDataSpec.diskFlowCapMinimum (Δ i) ≤ ε / (4 * Real.pi) :=
      (div_le_iff₀ him).2 hi
    refine (cap_integral_bound hiη.le him (by positivity) (fun t _ => disk_cap_min_le _ _ t)
      (fun t _ => (disk_cap_speed _ _ t).le)).trans_lt ?_
    calc
      _ ≤ ε / (4 * Real.pi) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = ε / 2 := by field_simp; ring
      _ < ε := by linarith
  · have hv : volume unitDisk < ⊤ := measure_ball_lt_top
    let K : ℝ := max 1000 (volume unitDisk).toReal
    have hK : 1000 ≤ K := le_max_left _ _
    refine ⟨K, by linarith, ?_⟩
    filter_upwards [hdata, hm] with i hd him
    rcases hd with ⟨_, _, hL, _, hb, _⟩
    have hΔ := holomorphic_displacement hL
    have hsup : ∀ z ∈ disk 0 (3 / 2), ‖Δ i z‖ ≤ RtFlowDataSpec.diskFlowSize (Δ i) :=
      fun z hz => le_csSup hb ⟨z, hz, rfl⟩
    have hτ0 : 0 ≤ RtFlowDataSpec.diskFlowSize (Δ i) :=
      (norm_nonneg _).trans (hsup 0 (mem_ball_self (by norm_num)))
    refine ⟨⟨none, by simp [FlowDomain.capIndices]⟩, ?_, ?_, ?_, ?_⟩
    · exact ball_subset_ball (by norm_num)
    · intro c hc
      have he : c = none := by simpa [FlowDomain.capIndices] using hc
      subst c
      have hmem (t : ℝ) :
          (FlowDomain.disk (W i) (Δ i)).capLift none t ∈ flowCollar (.disk (W i) (Δ i)) := by
        change dist _ (0 : ℂ) < 5 / 4
        rw [dist_zero_right, disk_cap_norm]
        norm_num
      refine ⟨fun t _ => hmem t, cap_integrable (D := .disk (W i) (Δ i)) (c := none) him hΔ ?_ ?_
        (fun t _ => disk_cap_min_le _ _ t) (disk_cap_speed _ _)⟩
      · change Continuous (fun t : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)))
        fun_prop
      · exact fun t _ => disk_ball_subset (hmem t) (mem_closedBall_self (by norm_num))
    · intro z hz
      have hball := disk_ball_subset hz
      have he := displacement_estimates hΔ
        (fun w hw => (hsup w hw).trans (by linarith)) hτ0 le_rfl hball
      have hKτ := mul_le_mul_of_nonneg_right hK hτ0
      refine ⟨hball, he.1.trans hKτ, ?_⟩
      simpa [FlowDomain.derivativeWeight, FlowDomain.Δ, FlowDomain.τ] using he.2.trans
        (mul_le_mul_of_nonneg_right hKτ (by positivity : 0 ≤ ((1 : ℝ)^2)⁻¹))
    · change (∫⁻ _ in unitDisk, ENNReal.ofReal 1 ∂volume) ≤ ENNReal.ofReal K
      rw [ENNReal.ofReal_one, lintegral_const, one_mul, Measure.restrict_apply_univ,
        ← ENNReal.ofReal_toReal hv.ne]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

private theorem lower_cap_mem {C : CylinderData} {e : ℝ}
    (he : C.heights.lower = (e : EReal)) :
    C.capHeight .lower ∈ (FlowDomain.cylinder C).capHeights :=
  ⟨.lower, ⟨e, he⟩, rfl⟩

private theorem upper_cap_mem {C : CylinderData} {e : ℝ}
    (he : C.heights.upper = (e : EReal)) :
    C.capHeight .upper ∈ (FlowDomain.cylinder C).capHeights :=
  ⟨.upper, ⟨e, he⟩, rfl⟩

private theorem radius_le_shifted_gap {d g : ℝ} (hd : d ≤ |g|) (hg : -(1/4) < g) :
    (1 + d) / 4 ≤ g + 1 := by
  rcases le_or_gt 0 g with h | h
  · rw [abs_of_nonneg h] at hd
    linarith
  · rw [abs_of_neg h] at hd
    linarith

private theorem cylinder_ball_subset {C : CylinderData} {m : ℝ}
    (hl : C.heights.lower ≠ ⊤) (hu : C.heights.upper ≠ ⊥)
    (hc : CylinderCaps C m) {z : ℂ} (hz : z ∈ flowCollar (.cylinder C)) :
    closedBall z ((1 + infDist z.im (FlowDomain.cylinder C).capHeights) / 4) ⊆
      (FlowDomain.cylinder C).displacementDomain := by
  let d := infDist z.im (FlowDomain.cylinder C).capHeights
  intro w hw
  have hdiff : |w.im - z.im| ≤ (1 + d) / 4 :=
    (by simpa only [Real.dist_eq] using im_dist_le w z : |w.im - z.im| ≤ dist w z).trans
      (mem_closedBall.mp hw)
  change C.heights.lower < ((w.im + 4 : ℝ) : EReal) ∧
    ((w.im - 4 : ℝ) : EReal) < C.heights.upper
  change C.truncatedHeights.lower < ((z.im + 1/4 : ℝ) : EReal) ∧
    ((z.im - 1/4 : ℝ) : EReal) < C.truncatedHeights.upper at hz
  constructor
  · cases he : C.heights.lower using EReal.rec with
    | bot => exact EReal.bot_lt_coe _
    | top => exact (hl he).elim
    | coe e =>
      have ht : C.truncatedHeights.lower = (C.capHeight .lower : EReal) := by
        simp [CylinderData.truncatedHeights, he]
      have hz' := EReal.coe_lt_coe_iff.mp (ht ▸ hz.1)
      have hcap := (hc.2 .lower e he).1.1
      have hd : d ≤ |z.im - C.capHeight .lower| := by
        simpa only [Real.dist_eq] using (infDist_le_dist_of_mem (x := z.im) (lower_cap_mem he))
      have hr := radius_le_shifted_gap hd (show -(1/4) < z.im - C.capHeight .lower by linarith)
      exact EReal.coe_lt_coe_iff.mpr (by linarith [(abs_le.mp hdiff).1])
  · cases he : C.heights.upper using EReal.rec with
    | bot => exact (hu he).elim
    | top => exact EReal.coe_lt_top _
    | coe e =>
      have ht : C.truncatedHeights.upper = (C.capHeight .upper : EReal) := by
        simp [CylinderData.truncatedHeights, he]
      have hz' := EReal.coe_lt_coe_iff.mp (ht ▸ hz.2)
      have hcap := (hc.2 .upper e he).1.1
      have hd : d ≤ |C.capHeight .upper - z.im| := by
        simpa only [Real.dist_eq, abs_sub_comm] using
          (infDist_le_dist_of_mem (x := z.im) (upper_cap_mem he))
      have hr := radius_le_shifted_gap hd (show -(1/4) < C.capHeight .upper - z.im by linarith)
      exact EReal.coe_lt_coe_iff.mpr (by linarith [(abs_le.mp hdiff).2])

private theorem truncated_contains_zero {C : CylinderData} {m : ℝ}
    (hl : C.heights.lower < ((-3 : ℝ) : EReal)) (hu : ((3 : ℝ) : EReal) < C.heights.upper)
    (hc : CylinderCaps C m) :
    C.truncatedHeights.lower < ((0 : ℝ) : EReal) ∧
      ((0 : ℝ) : EReal) < C.truncatedHeights.upper := by
  constructor
  · cases he : C.heights.lower using EReal.rec with
    | bot => simp [CylinderData.truncatedHeights, he]
    | top => simp [he] at hl
    | coe e =>
      have he' := EReal.coe_lt_coe_iff.mp (he ▸ hl)
      have hcap := (hc.2 .lower e he).1.2
      simp only [CylinderData.truncatedHeights, he, EReal.coe_ne_bot, ite_false, EReal.coe_lt_coe_iff]
      linarith
  · cases he : C.heights.upper using EReal.rec with
    | bot => simp [he] at hu
    | top => simp [CylinderData.truncatedHeights, he]
    | coe e =>
      have he' := EReal.coe_lt_coe_iff.mp (he ▸ hu)
      have hcap := (hc.2 .upper e he).1.2
      simp only [CylinderData.truncatedHeights, he, EReal.coe_ne_top, ite_false, EReal.coe_lt_coe_iff]
      linarith

private theorem cylinder_omega_subset (C : CylinderData) :
    (FlowDomain.cylinder C).omegaLift ⊆ flowCollar (.cylinder C) := by
  intro z hz
  change C.truncatedHeights.lower < ((z.im + 0 : ℝ) : EReal) ∧
    ((z.im - 0 : ℝ) : EReal) < C.truncatedHeights.upper at hz
  exact ⟨hz.1.trans (EReal.coe_lt_coe_iff.mpr (by linarith)),
    (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hz.2⟩

private theorem cylinder_cap_collar {C : CylinderData}
    (hzero : C.truncatedHeights.lower < ((0 : ℝ) : EReal) ∧
      ((0 : ℝ) : EReal) < C.truncatedHeights.upper)
    {c : Option CylinderEnd} (hc : c ∈ (FlowDomain.cylinder C).capIndices) (t : ℝ) :
    (FlowDomain.cylinder C).capLift c t ∈ flowCollar (.cylinder C) := by
  rcases hc with ⟨s, ⟨e, he⟩, rfl⟩
  have him : ((FlowDomain.cylinder C).capLift (some s) t).im = C.capHeight s := by
    simp [FlowDomain.capLift, Complex.mul_im]
  change C.truncatedHeights.lower < ((_ + 1/4 : ℝ) : EReal) ∧
    ((_ - 1/4 : ℝ) : EReal) < C.truncatedHeights.upper
  rw [him]
  cases s with
  | lower =>
    have ht : C.truncatedHeights.lower = (C.capHeight .lower : EReal) := by
      simp [CylinderData.truncatedHeights, CylinderInterval.endpoint] at he ⊢
      simp [he]
    rw [ht]
    exact ⟨EReal.coe_lt_coe_iff.mpr (by linarith),
      (EReal.coe_lt_coe_iff.mpr (by
        have := EReal.coe_lt_coe_iff.mp (ht ▸ hzero.1)
        linarith)).trans hzero.2⟩
  | upper =>
    have ht : C.truncatedHeights.upper = (C.capHeight .upper : EReal) := by
      simp [CylinderData.truncatedHeights, CylinderInterval.endpoint] at he ⊢
      simp [he]
    rw [ht]
    exact ⟨hzero.1.trans (EReal.coe_lt_coe_iff.mpr (by
        have := EReal.coe_lt_coe_iff.mp (ht ▸ hzero.2)
        linarith)), EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private def heightDensity (a t : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 + (t - a)^2)⁻¹)

private theorem measurable_heightDensity (a : ℝ) : Measurable (heightDensity a) := by
  unfold heightDensity
  fun_prop

private theorem lintegral_heightDensity (a : ℝ) :
    (∫⁻ y, heightDensity a y ∂volume) = ENNReal.ofReal Real.pi := by
  have hmeas : Measurable (fun y : ℝ => y + -a) := by fun_prop
  have he : heightDensity a = fun y => heightDensity 0 (y + -a) := by
    funext y
    simp [heightDensity, sub_eq_add_neg]
  rw [he]
  rw [← lintegral_map (measurable_heightDensity 0) hmeas, map_add_right_eq_self]
  simp only [heightDensity, sub_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
    (Eventually.of_forall fun x => by positivity), integral_univ_inv_one_add_sq]

private theorem cylinder_weight_area {C : CylinderData}
    (hne : (FlowDomain.cylinder C).capHeights.Nonempty) :
    (∫⁻ z in (FlowDomain.cylinder C).flatRepresentatives,
      ENNReal.ofReal ((FlowDomain.cylinder C).derivativeWeight z) ∂planeArea) ≤
      ENNReal.ofReal (2 * Real.pi) := by
  let D := FlowDomain.cylinder C
  have hcaps : D.capHeights ⊆ {C.capHeight .lower, C.capHeight .upper} := by
    rintro _ ⟨s, _, rfl⟩
    cases s <;> simp
  have hcompact : IsCompact D.capHeights :=
    ((finite_singleton (C.capHeight .upper)).insert (C.capHeight .lower)).subset hcaps |>.isCompact
  let density : ℝ → ℝ≥0∞ :=
    fun y => heightDensity (C.capHeight .lower) y + heightDensity (C.capHeight .upper) y
  have hmeas : Measurable density := (measurable_heightDensity _).add (measurable_heightDensity _)
  have hle (z : ℂ) : ENNReal.ofReal (D.derivativeWeight z) ≤ density z.im := by
    obtain ⟨a, ha, he⟩ := hcompact.exists_infDist_eq_dist hne z.im
    have hbound : ENNReal.ofReal (D.derivativeWeight z) ≤ heightDensity a z.im := by
      change ENNReal.ofReal ((1 + infDist z.im D.capHeights)^2)⁻¹ ≤ _
      rw [he, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      apply inv_anti₀ (by positivity : 0 < 1 + (z.im - a)^2)
      nlinarith [sq_abs (z.im - a), abs_nonneg (z.im - a)]
    rcases hcaps ha with ha | ha
    · subst a
      exact hbound.trans le_self_add
    · have ha' : a = C.capHeight .upper := ha
      subst a
      exact hbound.trans le_add_self
  let I : Set ℝ := Ico 0 1
  let e := Complex.measurableEquivRealProd
  have hpres := Complex.volume_preserving_equiv_real_prod
  have hsubset : D.flatRepresentatives ⊆ e ⁻¹' (I ×ˢ (univ : Set ℝ)) :=
    fun z hz => ⟨hz.2, mem_univ _⟩
  calc
    _ ≤ ∫⁻ z in e ⁻¹' (I ×ˢ (univ : Set ℝ)), density z.im ∂volume :=
      (lintegral_mono hle).trans (lintegral_mono_set hsubset)
    _ = ∫⁻ v in I ×ˢ (univ : Set ℝ), density v.2 ∂volume :=
      hpres.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun v => density v.2) _
    _ = ∫⁻ x in I, ∫⁻ y : ℝ, density y ∂volume ∂volume := by
      rw [Measure.volume_eq_prod, setLIntegral_prod (fun v : ℝ × ℝ => density v.2)
        (hmeas.comp measurable_snd).aemeasurable, Measure.restrict_univ]
    _ = ENNReal.ofReal (2 * Real.pi) := by
      have hd : (∫⁻ y : ℝ, density y ∂volume) = ENNReal.ofReal (2 * Real.pi) := by
        unfold density
        rw [lintegral_add_right _ (measurable_heightDensity _), lintegral_heightDensity,
          lintegral_heightDensity, ← ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le, two_mul]
      rw [hd, setLIntegral_const]
      simp [I, Real.volume_Ico]

private theorem truncated_heights_tendsto {ι : Type*} {l : Filter ι} {C : ι → CylinderData}
    {m : ι → ℝ} (hc : ∀ᶠ i in l, CylinderCaps (C i) (m i))
    (hl : Tendsto (fun i => (C i).heights.lower) l (𝓝 ⊥))
    (hu : Tendsto (fun i => (C i).heights.upper) l (𝓝 ⊤)) :
    Tendsto (fun i => (C i).truncatedHeights.lower) l (𝓝 ⊥) ∧
      Tendsto (fun i => (C i).truncatedHeights.upper) l (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_bot_iff_real] at hl ⊢
  rw [EReal.tendsto_nhds_top_iff_real] at hu ⊢
  constructor
  · intro y
    filter_upwards [hc, hl (y - 2)] with i hcap h
    cases he : (C i).heights.lower using EReal.rec with
    | bot => simp [CylinderData.truncatedHeights, he]
    | top => simp [he] at h
    | coe e =>
      have he' := EReal.coe_lt_coe_iff.mp (he ▸ h)
      have hbound := (hcap.2 .lower e he).1.2
      simp only [CylinderData.truncatedHeights, he, EReal.coe_ne_bot, ite_false, EReal.coe_lt_coe_iff]
      linarith
  · intro y
    filter_upwards [hc, hu (y + 2)] with i hcap h
    cases he : (C i).heights.upper using EReal.rec with
    | bot => simp [he] at h
    | top => simp [CylinderData.truncatedHeights, he]
    | coe e =>
      have he' := EReal.coe_lt_coe_iff.mp (he ▸ h)
      have hbound := (hcap.2 .upper e he).1.2
      simp only [CylinderData.truncatedHeights, he, EReal.coe_ne_top, ite_false, EReal.coe_lt_coe_iff]
      linarith

theorem cylinderFlowBounds : RtFlowBoundsSpec.cylinderFlowBounds_type := by
  intro ι l r C η mStar H
  rcases H with ⟨⟨hη, _⟩, hOne, hTwo⟩
  obtain ⟨hdata, hτ, hlower, hupper, _⟩ := hOne
  obtain ⟨hcaps, _, hsmall⟩ := hTwo
  refine ⟨⟨?_, hτ, ?_⟩, truncated_heights_tendsto (hcaps.mono fun i hi => hi.2.1) hlower hupper⟩
  · intro ε hε
    filter_upwards [hη, hcaps, hsmall.def (half_pos hε)] with i hiη hiCaps hi
    rcases hiCaps with ⟨_, hCap, _⟩
    intro c hc
    rcases hc with ⟨s, ⟨e, he⟩, rfl⟩
    have hm := hCap.1
    rw [Real.norm_eq_abs, abs_of_pos hiη, Real.norm_eq_abs, abs_of_pos hm] at hi
    have hratio : η i / mStar (C i).τ ≤ ε / 2 := (div_le_iff₀ hm).2 hi
    calc
      _ ≤ (η i / mStar (C i).τ) * 1 :=
        cap_integral_bound (D := .cylinder (C i)) (c := some s)
          hiη.le hm zero_le_one (fun t _ => (hCap.2 s e he).2.2 t)
          (fun t _ => (cylinder_cap_speed _ _ t).le)
      _ ≤ ε / 2 := by simpa using hratio
      _ < ε := by linarith
  · let K : ℝ := max 1000 (2 * Real.pi)
    have hK : 1000 ≤ K := le_max_left _ _
    have hl : ∀ᶠ i in l, (C i).heights.lower < ((-3 : ℝ) : EReal) :=
      hlower.eventually_lt_const (EReal.bot_lt_coe _)
    have hu : ∀ᶠ i in l, ((3 : ℝ) : EReal) < (C i).heights.upper :=
      hupper.eventually_const_lt (EReal.coe_lt_top _)
    refine ⟨K, by linarith, ?_⟩
    filter_upwards [hcaps, hdata, hl, hu] with i hCaps hData hL hU
    rcases hCaps with ⟨⟨s, e, he⟩, hc, _⟩
    rcases hData with ⟨hτpos, _, _, _, hLift, _⟩
    have hzero := truncated_contains_zero hL hU hc
    have hl' : (C i).heights.lower ≠ ⊤ := ne_of_lt (hL.trans (EReal.coe_lt_top _))
    have hu' : (C i).heights.upper ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans hU)
    have he' : s ∈ (FlowDomain.cylinder (C i)).finiteEnds := ⟨e, he⟩
    refine ⟨⟨some s, ⟨s, he', rfl⟩⟩, cylinder_omega_subset _, ?_, ?_, ?_⟩
    · intro c hc'
      have hmem := cylinder_cap_collar hzero hc'
      rcases hc' with ⟨s', ⟨e', he'⟩, rfl⟩
      refine ⟨fun t _ => hmem t, cap_integrable (D := .cylinder (C i)) (c := some s') hc.1
        (holomorphic_displacement hLift.1)
        ?_ ?_ (fun t _ => (hc.2 s' e' he').2.2 t) (cylinder_cap_speed _ _)⟩
      · change Continuous (fun t : ℝ => (t : ℂ) + ((C i).capHeight s' : ℂ) * Complex.I)
        fun_prop
      · intro t _
        have hb := cylinder_ball_subset hl' hu' hc (hmem t)
        have hd : 0 ≤ infDist ((FlowDomain.cylinder (C i)).capLift (some s') t).im
            (FlowDomain.cylinder (C i)).capHeights := infDist_nonneg
        exact hb (mem_closedBall_self (by linarith))
    · intro z hz
      let p := 1 + infDist z.im (FlowDomain.cylinder (C i)).capHeights
      have hp : 1 ≤ p := le_add_of_nonneg_right infDist_nonneg
      have hb := cylinder_ball_subset hl' hu' hc hz
      have H := displacement_estimates (holomorphic_displacement hLift.1) hLift.2.2 hτpos.le hp hb
      have hKτ := mul_le_mul_of_nonneg_right hK hτpos.le
      refine ⟨(closedBall_subset_closedBall (by linarith)).trans hb, H.1.trans hKτ, ?_⟩
      exact H.2.trans (mul_le_mul_of_nonneg_right hKτ (by positivity : 0 ≤ (p^2)⁻¹))
    · exact (cylinder_weight_area ⟨(C i).capHeight s, ⟨s, he', rfl⟩⟩).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end YeChenII
