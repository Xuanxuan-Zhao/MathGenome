import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.OpStraight
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRectangleWeak
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

open Set Function MeasureTheory Metric Complex
open scoped ENNReal NNReal

namespace YeChenII

namespace OpStraight

open RtRectangleDefSpec (trimmedRectangle RectangleSmallStep)
open DiskSpec (HolomorphicOn UnivalentOn planeArea)
open private rectangle_open rectangle_convex rectangle_margin
  derivative_of_bounded_holomorphic bounded_perturbation_inverse
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRectangleAverage

private theorem rectangle_mono {X Y s t : ℝ} (h : t ≤ s) :
    trimmedRectangle X Y s ⊆ trimmedRectangle X Y t :=
  fun _ hz => rectangle_margin hz (by simpa using sub_nonneg.mpr h)

private theorem closedBall_subset_rectangle {X Y s t R : ℝ} {z : ℂ}
    (hz : z ∈ trimmedRectangle X Y s) (hR : R ≤ s - t) :
    closedBall z R ⊆ trimmedRectangle X Y t :=
  fun _ hw => rectangle_margin hz ((mem_closedBall_iff_norm.mp hw).trans hR)

private theorem integral_disk_eq_zero {g : ℂ → ℂ} {z : ℂ} {R : ℝ}
    (hg : ∀ w ∈ closedBall z R, DifferentiableAt ℂ g w)
    (hgzero : g z = 0) :
    ∫ w in closedBall z R, g w = 0 := by
  let D := closedBall z R
  let angle := Ioo (-Real.pi) Real.pi
  let F : ℝ × ℝ → ℂ := fun p => p.1 • g (circleMap z p.1 p.2)
  have hpolar (p : ℝ × ℝ) : Complex.polarCoord.symm p + z = circleMap z p.1 p.2 := by
    rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, add_comm z]
    simp
  have hcont : ContinuousOn F (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) := by
    apply continuous_fst.continuousOn.smul
    have hc : Continuous (fun p : ℝ × ℝ => circleMap z p.1 p.2) := by
      unfold circleMap
      fun_prop
    have hgcont : ContinuousOn g D := fun w hw => (hg w hw).continuousAt.continuousWithinAt
    apply hgcont.comp hc.continuousOn
    intro p hp
    rw [mem_closedBall, mem_sphere.mp (circleMap_mem_sphere' z p.1 p.2), abs_of_nonneg hp.1.1]
    exact hp.1.2
  calc
    ∫ w in D, g w = ∫ w : ℂ, D.indicator g (w + z) := by
      rw [integral_add_right_eq_self, integral_indicator isClosed_closedBall.measurableSet]
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ angle,
        p.1 • D.indicator g (Complex.polarCoord.symm p + z) := by
      rw [show Ioi (0 : ℝ) ×ˢ angle = Complex.polarCoord.target from rfl]
      exact (Complex.integral_comp_polarCoord_symm (fun w => D.indicator g (w + z))).symm
    _ = ∫ p in Ioc (0 : ℝ) R ×ˢ angle, F p := by
      have hsub : Ioc (0 : ℝ) R ×ˢ angle ⊆ Ioi (0 : ℝ) ×ˢ angle :=
        prod_mono Ioc_subset_Ioi_self Subset.rfl
      have hrewrite : (∫ p in Ioi (0 : ℝ) ×ˢ angle, (Ioc (0 : ℝ) R ×ˢ angle).indicator F p) =
          ∫ p in Ioc (0 : ℝ) R ×ˢ angle, F p := by
        rw [setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo), inter_eq_right.mpr hsub]
      rw [← hrewrite]
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hp₀ : 0 < p.1 := hp.1
      have heq : circleMap z p.1 p.2 ∈ D ↔ p.1 ≤ R := by
        change circleMap z p.1 p.2 ∈ closedBall z R ↔ _
        rw [mem_closedBall, mem_sphere.mp (circleMap_mem_sphere' z p.1 p.2), abs_of_pos hp₀]
      dsimp only
      rw [hpolar]
      by_cases hpR : p.1 ≤ R
      · have hp' : p ∈ Ioc (0 : ℝ) R ×ˢ angle := ⟨⟨hp₀, hpR⟩, hp.2⟩
        rw [indicator_of_mem (heq.mpr hpR), indicator_of_mem hp']
      · have hp' : p ∉ Ioc (0 : ℝ) R ×ˢ angle := fun hx => hpR hx.1.2
        rw [indicator_of_notMem (heq.not.mpr hpR), smul_zero, indicator_of_notMem hp']
    _ = ∫ t in Ioc (0 : ℝ) R, ∫ θ in angle, t • g (circleMap z t θ) := by
      rw [Measure.volume_eq_prod]
      apply setIntegral_prod
      rw [← Measure.volume_eq_prod]
      exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
    _ = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      have ht' : |t| ≤ R := by simpa only [abs_of_pos ht.1] using ht.2
      have hsub : closedBall z |t| ⊆ closedBall z R := closedBall_subset_closedBall ht'
      have hmean : Real.circleAverage g z t = 0 := by
        rw [← hgzero]
        apply DiffContOnCl.circleAverage
        refine ⟨fun w hw => (hg w (hsub (ball_subset_closedBall hw))).differentiableWithinAt, ?_⟩
        apply ContinuousOn.mono _ closure_ball_subset_closedBall
        exact fun w hw => (hg w (hsub hw)).continuousAt.continuousWithinAt
      rw [Real.circleAverage_eq_integral_add (-Real.pi), intervalIntegral.integral_comp_add_right (fun θ => g (circleMap z t θ)),
        zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring, smul_eq_zero] at hmean
      have hi := hmean.resolve_left (inv_ne_zero (by positivity))
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo] at hi
      change ∫ θ in Ioo (-Real.pi) Real.pi, t • g (circleMap z t θ) = 0
      rw [integral_smul, hi, smul_zero]

private theorem norm_le_of_disk_eLpNorm {f : ℂ → ℂ} {z : ℂ} {R L : ℝ}
    (hR : 0 < R) (hL : 0 ≤ L)
    (hf : ∀ w ∈ closedBall z R, DifferentiableAt ℂ f w)
    (h : eLpNorm f 2 (volume.restrict (closedBall z R)) ≤ ENNReal.ofReal L) :
    ‖f z‖ ≤ L / R := by
  let μ : Measure ℂ := volume.restrict (closedBall z R)
  have hfc : ContinuousOn f (closedBall z R) :=
    fun w hw => (hf w hw).continuousAt.continuousWithinAt
  have hfi : Integrable f μ := hfc.integrableOn_compact (isCompact_closedBall z R)
  have harea : μ univ = ENNReal.ofReal (Real.pi * R ^ 2) := by
    change volume.restrict (closedBall z R) univ = _
    rw [Measure.restrict_apply_univ, Complex.volume_closedBall, ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hR.le]
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]
  let : IsFiniteMeasure μ := ⟨harea ▸ ENNReal.ofReal_lt_top⟩
  have hmean : ∫ w, f w ∂μ = (Real.pi * R ^ 2) • f z := by
    have hg := integral_disk_eq_zero (g := fun w => f w - f z)
      (fun w hw => (hf w hw).sub_const _) (sub_self _)
    change ∫ w, f w - f z ∂μ = 0 at hg
    rw [integral_sub hfi (integrable_const _), integral_const, measureReal_def,
      harea, ENNReal.toReal_ofReal (by positivity), sub_eq_zero] at hg
    exact hg
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1 : ℝ≥0∞) ≤ 2 by norm_num) hfi.aestronglyMeasurable
  have hh' : eLpNorm f 1 μ ≤ eLpNorm f 2 μ * ENNReal.ofReal (Real.sqrt Real.pi * R) := by
    have hpow : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
        ENNReal.ofReal (Real.sqrt Real.pi * R) := by
      rw [harea, show (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hR.le]
    simpa only [hpow] using hh
  have hnorm : ENNReal.ofReal ((Real.pi * R ^ 2) * ‖f z‖) ≤ eLpNorm f 1 μ := by
    have h₁ := enorm_integral_le_lintegral_enorm (μ := μ) f
    rw [← eLpNorm_one_eq_lintegral_enorm hfi.aestronglyMeasurable, hmean,
      ← ofReal_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h₁
    exact h₁
  have h₂ := hnorm.trans (hh'.trans (mul_le_mul_left h _))
  rw [← ENNReal.ofReal_mul hL, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₂
  have hs : 1 ≤ Real.sqrt Real.pi := by
    have := Real.one_le_pi_div_two
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
    linarith
  have hsq := Real.sq_sqrt Real.pi_pos.le
  apply (le_div_iff₀ hR).2
  have hh₁ : ‖f z‖ * R * (Real.sqrt Real.pi * R) ≤ L * (Real.sqrt Real.pi * R) := by
    calc
      _ ≤ (Real.pi * R ^ 2) * ‖f z‖ := by
        have hle := mul_le_mul_of_nonneg_right hs (show 0 ≤ Real.sqrt Real.pi by positivity)
        rw [one_mul, ← pow_two, hsq] at hle
        nlinarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ R ^ 2 * ‖f z‖ by positivity)]
      _ ≤ _ := h₂
  exact le_of_mul_le_mul_right hh₁ (by positivity)

private theorem interior_bounds {Ψ : ℂ → ℂ} {X Y r K ε : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hε : 0 ≤ ε)
    (hΨ : HolomorphicOn (trimmedRectangle X Y (3 * r)) Ψ)
    (hL : eLpNorm (fun z => Ψ z - z) 2
      (planeArea.restrict (trimmedRectangle X Y (3 * r))) ≤ ENNReal.ofReal (K * ε / r)) :
    ∀ z ∈ trimmedRectangle X Y (4 * r),
      ‖Ψ z - z‖ ≤ 8 * K * ε / r ^ 2 ∧ ‖deriv Ψ z - 1‖ ≤ 8 * K * ε / r ^ 3 := by
  let E : ℂ → ℂ := fun z => Ψ z - z
  have hE : ∀ w ∈ trimmedRectangle X Y (3 * r), DifferentiableAt ℂ E w :=
    fun w hw => (hΨ.2 w hw).sub differentiableAt_id
  have hval : ∀ w ∈ trimmedRectangle X Y (7 * r / 2), ‖E w‖ ≤ 2 * K * ε / r ^ 2 := by
    intro w hw
    have hsub := closedBall_subset_rectangle hw (show r / 2 ≤ 7 * r / 2 - 3 * r by linarith)
    have h := norm_le_of_disk_eLpNorm (by positivity : 0 < r / 2)
      (by positivity : 0 ≤ K * ε / r) (fun z hz => hE z (hsub hz))
      ((eLpNorm_mono_measure E (Measure.restrict_mono hsub le_rfl)).trans hL)
    convert h using 1
    ring
  intro z hz
  have hsub := closedBall_subset_rectangle hz (show r / 2 ≤ 4 * r - 7 * r / 2 by linarith)
  have hdiff : DifferentiableOn ℂ E (ball z (r / 2)) := fun w hw =>
    (hE w (rectangle_mono (by linarith) (hsub (ball_subset_closedBall hw)))).differentiableWithinAt
  have hd := derivative_of_bounded_holomorphic (by positivity : 0 < r / 2) hdiff
    (fun w hw => hval w (hsub (ball_subset_closedBall hw)))
  have hder : deriv E z = deriv Ψ z - 1 := by
    exact ((hΨ.2 z (rectangle_mono (by linarith) hz)).hasDerivAt.sub (hasDerivAt_id z)).deriv
  rw [hder] at hd
  refine ⟨(hval z (rectangle_mono (by linarith) hz)).trans ?_, hd.trans_eq ?_⟩
  · exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hK.le hε]) (by positivity)
  · ring

private theorem close_to_identity {Ψ : ℂ → ℂ} {X Y r B : ℝ}
    (hr : 0 < r) (hΨ : HolomorphicOn (trimmedRectangle X Y (4 * r)) Ψ)
    (hval : ∀ z ∈ trimmedRectangle X Y (4 * r), ‖Ψ z - z‖ ≤ B) (hB : B ≤ r)
    (hder : ∀ z ∈ trimmedRectangle X Y (4 * r), ‖deriv Ψ z - 1‖ ≤ 1 / 2) :
    UnivalentOn (trimmedRectangle X Y (4 * r)) Ψ ∧
      trimmedRectangle X Y (5 * r) ⊆ Ψ '' trimmedRectangle X Y (4 * r) := by
  let E : ℂ → ℂ := fun z => Ψ z - z
  have hE (z) (hz : z ∈ trimmedRectangle X Y (4 * r)) :
      HasDerivAt E (deriv Ψ z - 1) z :=
    (hΨ.2 z hz).hasDerivAt.sub (hasDerivAt_id z)
  have hLip : LipschitzOnWith (1 / 2 : ℝ≥0) E (trimmedRectangle X Y (4 * r)) := by
    refine (rectangle_convex X Y _).lipschitzOnWith_of_nnnorm_deriv_le
      (𝕜 := ℂ) (fun z hz => (hE z hz).differentiableAt) (fun z hz => ?_)
    rw [(hE z hz).deriv]
    exact_mod_cast hder z hz
  refine ⟨⟨hΨ, ?_⟩, ?_⟩
  · intro x hx y hy heq
    have h := hLip.dist_le_mul x hx y hy
    simp only [E, dist_eq_norm, heq, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat] at h
    rw [show Ψ y - x - (Ψ y - y) = -(x - y) by abel, norm_neg] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x - y)]))
  · intro a ha
    have hsub := closedBall_subset_rectangle ha (show r ≤ 5 * r - 4 * r by linarith)
    obtain ⟨u, ⟨hu, heq⟩, _⟩ :=
      bounded_perturbation_inverse hval hB hr.le hsub hLip (by norm_num)
    exact ⟨u, hsub hu, by change u + (Ψ u - u) = a at heq; linear_combination heq⟩

private theorem horizontal (lower upper : ℝ) (hl : 0 < lower) (hlu : lower ≤ upper) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
      ∀ X Y r d ε P, RectangleSmallStep lower upper r₀ X Y r d ε P →
        ∃ Ψ : ℂ → ℂ,
          UnivalentOn (trimmedRectangle X Y (4 * r)) Ψ ∧
          trimmedRectangle X Y (5 * r) ⊆ Ψ '' trimmedRectangle X Y (4 * r) ∧
          MapsTo P (trimmedRectangle X Y (5 * r)) (trimmedRectangle X Y (4 * r)) ∧
          (∀ z ∈ trimmedRectangle X Y (5 * r), Ψ (P z) = Ψ z + (d : ℂ)) ∧
          (∀ z ∈ trimmedRectangle X Y (4 * r),
            ‖Ψ z - z‖ ≤ C * ε / r ^ 2 ∧ ‖deriv Ψ z - 1‖ ≤ C * ε / r ^ 3) := by
  obtain ⟨r₁, c, A, hr₁, _, hA, havg⟩ := YeChenII.rectangleAverage lower upper hl hlu
  obtain ⟨r₂, K, hr₂, hK, hweak⟩ :=
    RtRectangleWeak.straighten lower upper A (2 * upper + 1) hl hlu hA (by linarith)
  let C := 8 * K
  have hC : 0 < C := by dsimp [C]; positivity
  let r₀ := min r₁ (min r₂ (min 1 ((2 * C)⁻¹)))
  refine ⟨r₀, C, by dsimp [r₀]; positivity, hC, ?_⟩
  intro X Y r d ε P h
  obtain ⟨hs, ⟨hr, hrr, hd, hd₂, he, he₅⟩, hP, hstep⟩ := h
  have hr₁' : r < r₁ := hrr.trans_le (min_le_left ..)
  have hrmin : r < min r₂ (min 1 ((2 * C)⁻¹)) := hrr.trans_le (min_le_right ..)
  have hr₂' : r < r₂ := hrmin.trans_le (min_le_left ..)
  have hr' : r < min 1 ((2 * C)⁻¹) := hrmin.trans_le (min_le_right ..)
  have hrone : r < 1 := hr'.trans_le (min_le_left ..)
  have hrC : r < (2 * C)⁻¹ := hr'.trans_le (min_le_right ..)
  by_cases hzero : ε = 0
  · subst ε
    have hp (z) (hz : z ∈ trimmedRectangle X Y (5 * r)) : P z = z + (d : ℂ) := by
      have hb := hstep z (rectangle_mono (by positivity) hz)
      rw [zero_mul, norm_le_zero_iff] at hb
      linear_combination hb
    refine ⟨id, ⟨⟨rectangle_open X Y _, fun _ _ => differentiableAt_id⟩, injOn_id _⟩,
      ?_, ?_, hp, ?_⟩
    · simpa only [image_id] using rectangle_mono (show 4 * r ≤ 5 * r by linarith)
    · intro z hz
      apply rectangle_margin hz
      rw [hp z hz]
      simpa using (show |d| ≤ 5 * r - 4 * r by nlinarith)
    · intro z hz
      simp
  have havg' := havg X Y r d ε P
    ⟨hs, ⟨hr, hr₁', hd, hd₂, he, he₅⟩, hP, hstep⟩ (lt_of_le_of_ne he (Ne.symm hzero))
  obtain ⟨Q, χ, T, _, _, _, _, _, _, hΘ⟩ := havg'
  obtain ⟨H, dx, dy, Ψ, _, _, _, _, hΨ, _, hL, hmaps, hid⟩ :=
    hweak X Y r d ε c P _ T ⟨hs, ⟨hr, hr₂', hd, hd₂, he, he₅⟩, hP, hstep⟩ hΘ
  have hbounds := interior_bounds hr hK he hΨ hL
  have hsmall : C * r ≤ 1 / 2 := by
    have hmul : r * (2 * C) < 1 := (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp
      (by rwa [one_div])
    nlinarith
  have hpow : r ^ 2 ≤ r := by nlinarith
  have hdsmall : C * ε / r ^ 3 ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity)).2
    calc
      C * ε ≤ C * r ^ 5 := mul_le_mul_of_nonneg_left he₅ hC.le
      _ = (C * r ^ 2) * r ^ 3 := by ring
      _ ≤ (1 / 2) * r ^ 3 :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hpow hC.le).trans hsmall) (by positivity)
  have hvsmall : C * ε / r ^ 2 ≤ r := by
    apply (div_le_iff₀ (by positivity)).2
    have hh := (div_le_iff₀ (show 0 < r ^ 3 by positivity)).mp hdsmall
    nlinarith
  have hΨ₄ : HolomorphicOn (trimmedRectangle X Y (4 * r)) Ψ :=
    ⟨rectangle_open X Y _, fun z hz => hΨ.2 z (rectangle_mono (by linarith) hz)⟩
  obtain ⟨huniv, himage⟩ := close_to_identity hr hΨ₄ (fun z hz => (hbounds z hz).1)
    hvsmall (fun z hz => (hbounds z hz).2.trans hdsmall)
  exact ⟨Ψ, huniv, himage, hmaps, hid, hbounds⟩

end OpStraight

open OpStraight
open RtRectangleDefSpec (trimmedRectangle placedRectangle rectangleStepVector RectangleSmallStep)
open DiskSpec (HolomorphicOn)
open private rectangle_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRectangleAverage

theorem opStraight : OpStraightSpec.opStraight_type := by
  intro lower upper hl hlu
  obtain ⟨r₀, C, hr₀, hC, hhoriz⟩ := horizontal lower upper hl hlu
  refine ⟨r₀, C, hr₀, hC, ?_⟩
  intro center phase X Y r d ε P h
  obtain ⟨hs, hr, hP, hstep⟩ := h
  let u : ℂ := phase
  have hu : ‖u‖ = 1 := phase.property
  have hu₀ : u ≠ 0 := by intro he; simp [he] at hu
  have hui : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
  let A : ℂ → ℂ := fun z => center + u * z
  let B : ℂ → ℂ := fun z => u⁻¹ * (z - center)
  have hBA (z) : B (A z) = z := by dsimp [A, B]; field_simp; ring
  have hAB (z) : A (B z) = z := by dsimp [A, B]; field_simp; ring
  have hA (z) : HasDerivAt A u z := by
    simpa [A] using ((hasDerivAt_id z).const_mul u).const_add center
  have hB (z) : HasDerivAt B u⁻¹ z := by
    simpa [B] using ((hasDerivAt_id z).sub_const center).const_mul u⁻¹
  let P₀ := B ∘ P ∘ A
  have hp₀ : RectangleSmallStep lower upper r₀ X Y r d ε P₀ := by
    refine ⟨hs, hr, ⟨rectangle_open X Y 0, ?_⟩, ?_⟩
    · intro z hz
      exact (hB _).differentiableAt.comp z
        ((hP.2 _ ⟨z, hz, rfl⟩).comp z (hA z).differentiableAt)
    · intro z hz
      have heq : P₀ z - z - (d : ℂ) = u⁻¹ * (P (A z) - A z - u * (d : ℂ)) := by
        dsimp [P₀, A, B, Function.comp_def]
        field_simp
        ring
      rw [heq, norm_mul, hui, one_mul]
      exact hstep (A z) ⟨z, hz, rfl⟩
  obtain ⟨F, hF, hcover, hmaps, hid, hbound⟩ := hhoriz X Y r d ε P₀ hp₀
  let Ψ := A ∘ F ∘ B
  have hplace (s : ℝ) : placedRectangle center phase X Y s =
      B ⁻¹' trimmedRectangle X Y s := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change B (A w) ∈ trimmedRectangle X Y s
      rwa [hBA]
    · intro hz
      exact ⟨B z, hz, hAB z⟩
  have hΨ (z) : Ψ (A z) = A (F z) := by
    change A (F (B (A z))) = _
    rw [hBA]
  have hstep₀ (z) : P (A z) = A (P₀ z) := (hAB _).symm
  refine ⟨Ψ, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change IsOpen (placedRectangle center phase X Y (4 * r))
    rw [hplace]
    exact (rectangle_open X Y _).preimage (continuous_iff_continuousAt.mpr fun z => (hB z).continuousAt)
  · rintro _ ⟨z, hz, rfl⟩
    exact (hA _).differentiableAt.comp _
      ((hF.1.2 _ (by rwa [hBA])).comp _ (hB _).differentiableAt)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ heq
    rw [hΨ, hΨ] at heq
    have heq₀ := congrArg B heq
    simp only [hBA] at heq₀
    rw [hF.2 hx hy heq₀]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hcover hz
    exact ⟨A w, ⟨w, hw, rfl⟩, hΨ w⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨P₀ z, hmaps hz, (hstep₀ z).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hstep₀, hΨ, hid z hz, hΨ]
    change center + u * (F z + (d : ℂ)) = center + u * F z + u * (d : ℂ)
    ring
  · rintro _ ⟨z, hz, rfl⟩
    have hderiv : deriv Ψ (A z) = deriv F z := by
      have hz' : B (A z) ∈ trimmedRectangle X Y (4 * r) := by rwa [hBA]
      have hh := (hA (F (B (A z)))).comp (A z)
        ((hF.1.2 _ hz').hasDerivAt.comp (A z) (hB (A z)))
      change HasDerivAt Ψ (u * (deriv F (B (A z)) * u⁻¹)) (A z) at hh
      rw [hBA] at hh
      have heq : u * (deriv F z * u⁻¹) = deriv F z := by field_simp
      rw [heq] at hh
      exact hh.deriv
    rw [hΨ, hderiv]
    have heq : A (F z) - A z = u * (F z - z) := by dsimp [A]; ring
    rw [heq, norm_mul, hu, one_mul]
    exact hbound z hz

end YeChenII
