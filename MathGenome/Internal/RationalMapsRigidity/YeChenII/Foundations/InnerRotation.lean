import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.InnerRotation
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ConformalArea
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

namespace YeChenII

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology ComplexConjugate

private def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / n.factorial

private theorem taylorSeries {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {R : ℝ≥0} (hR : 0 < R) (h1 : (R : ℝ) < 1) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff f)) 0 R := by
  have hp := (hf.mono (closedBall_subset_ball h1)).hasFPowerSeriesOnBall
    (R := R) (by exact_mod_cast hR)
  have he := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  rwa [he] at hp

private theorem taylorHasSum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => taylorCoeff f n * z ^ n) (f z) := by
  let R : ℝ≥0 := ⟨(‖z‖ + 1) / 2, by positivity⟩
  have hR : 0 < R := by exact_mod_cast (show 0 < (‖z‖ + 1) / 2 by positivity)
  have hz' : z ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
    rw [Metric.eball_coe, mem_ball, dist_zero_right]
    change ‖z‖ < (‖z‖ + 1) / 2
    linarith
  simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    using (taylorSeries hf hR (by change (‖z‖ + 1) / 2 < 1; linarith)).hasSum hz'

private theorem taylorNormSummable {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    Summable (fun n => ‖taylorCoeff f n * (r : ℂ) ^ n‖) := by
  let R : ℝ≥0 := ⟨(r + 1) / 2, by positivity⟩
  let s : ℝ≥0 := ⟨r, hr⟩
  have hR : 0 < R := by exact_mod_cast (show 0 < (r + 1) / 2 by positivity)
  have hs : (s : ℝ≥0∞) < (R : ℝ≥0∞) := by
    exact_mod_cast (show r < (r + 1) / 2 by linarith)
  have hh := (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff f)).summable_norm_mul_pow
    (hs.trans_le (taylorSeries hf hR (by change (r + 1) / 2 < 1; linarith)).r_le)
  simp only [FormalMultilinearSeries.ofScalars_norm] at hh
  change Summable (fun n => ‖taylorCoeff f n‖ * r ^ n) at hh
  simpa only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr] using hh

private theorem angularOrthogonality (m n : ℕ) (a b : ℂ) :
    (∫ t in (0 : ℝ)..2 * π,
      (a * exp ((m : ℂ) * (t * I)) * conj (b * exp ((n : ℂ) * (t * I)))).re) =
      if m = n then (2 * π) * (a * conj b).re else 0 := by
  have he (t : ℝ) :
      a * exp ((m : ℂ) * (t * I)) * conj (b * exp ((n : ℂ) * (t * I))) =
      (a * conj b) * exp (((m : ℂ) - n) * I * t) := by
    rw [map_mul, ← exp_conj]
    simp only [map_mul, conj_natCast, conj_ofReal, conj_I]
    rw [mul_mul_mul_comm, ← exp_add]
    congr 2
    ring_nf
  simp_rw [he]
  by_cases h : m = n
  · subst n
    simp [intervalIntegral.integral_const]
    ring_nf
  · have hc : ((m : ℂ) - n) * I ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) I_ne_zero
    have hper : exp (((m : ℂ) - n) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
      convert exp_int_mul_two_pi_mul_I ((m : ℤ) - n) using 1
      push_cast
      ring_nf
    have hi : IntervalIntegrable
        (fun t : ℝ => a * conj b * exp (((m : ℂ) - n) * I * t)) volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    change (∫ t in (0 : ℝ)..2 * π, reCLM (a * conj b * exp (((m : ℂ) - n) * I * t))) = _
    rw [reCLM.intervalIntegral_comp_comm hi]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
    rw [hper]
    simp [h, reCLM_apply]

/-- Parseval on a circle strictly inside the disk, obtained from absolute convergence
of the double series for the squared modulus. -/
private theorem circleMeanTaylor {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n => ‖taylorCoeff f n‖ ^ 2 * r ^ (2 * n))
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  let a (n : ℕ) := taylorCoeff f n * (r : ℂ) ^ n
  let u (n : ℕ) (t : ℝ) := a n * exp ((n : ℂ) * (t * I))
  have hun (n : ℕ) (t : ℝ) : ‖u n t‖ = ‖a n‖ := by
    rw [show u n t = a n * exp (t * I) ^ n by simp only [u, exp_nat_mul]]
    simp
  have hus (t : ℝ) : HasSum (fun n => u n t) (f (circleMap 0 r t)) := by
    have hn : ‖circleMap (0 : ℂ) r t‖ < 1 := by simpa [abs_of_nonneg hr] using h1
    convert taylorHasSum hf hn using 1
    ext n
    simp [u, a, circleMap, mul_pow, exp_nat_mul, mul_assoc]
  let b (mn : ℕ × ℕ) := ‖a mn.1‖ * ‖a mn.2‖
  have ha : Summable (fun n => ‖a n‖) := taylorNormSummable hf hr h1
  have hb : Summable b := summable_mul_of_summable_norm
    (by simpa using ha : Summable fun n => ‖‖a n‖‖)
    (by simpa using ha : Summable fun n => ‖‖a n‖‖)
  let F (mn : ℕ × ℕ) (t : ℝ) := (u mn.1 t * conj (u mn.2 t)).re
  have hF (mn : ℕ × ℕ) : Continuous (F mn) := by
    dsimp [F, u]
    fun_prop
  have hFBound (mn : ℕ × ℕ) (t : ℝ) : ‖F mn t‖ ≤ b mn := by
    calc
      ‖F mn t‖ ≤ ‖u mn.1 t * conj (u mn.2 t)‖ := abs_re_le_norm _
      _ = b mn := by simp [b, hun]
  have hFSum (t : ℝ) : HasSum (fun mn => F mn t) (‖f (circleMap 0 r t)‖ ^ 2) := by
    have hc : HasSum (fun n => conj (u n t)) (conj (f (circleMap 0 r t))) :=
      conjCLE.toContinuousLinearMap.hasSum (hus t)
    have hprod : Summable (fun mn : ℕ × ℕ => u mn.1 t * conj (u mn.2 t)) :=
      hb.of_norm_bounded (fun mn => by simp [b, hun])
    have hp : HasSum (fun mn : ℕ × ℕ => u mn.1 t * conj (u mn.2 t))
        (f (circleMap 0 r t) * conj (f (circleMap 0 r t))) :=
      HasSum.mul (f := fun n => u n t) (g := fun n => conj (u n t)) (hus t) hc hprod
    simpa only [F, mul_conj', reCLM_apply, ← Complex.ofReal_pow, ofReal_re]
      using reCLM.hasSum hp
  have hsum : HasSum (fun mn => ∫ t in (0 : ℝ)..2 * π, F mn t)
      (∫ t in (0 : ℝ)..2 * π, ‖f (circleMap 0 r t)‖ ^ 2) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun mn _ => b mn)
    · intro mn
      exact (hF mn).aestronglyMeasurable
    · exact fun mn => ae_of_all _ fun t _ => hFBound mn t
    · exact ae_of_all _ fun _ _ => hb
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun t _ => hFSum t
  have horth (mn : ℕ × ℕ) :
      (∫ t in (0 : ℝ)..2 * π, F mn t) =
        if mn.1 = mn.2 then (2 * π) * ‖a mn.1‖ ^ 2 else 0 := by
    simp only [F, u, angularOrthogonality]
    split_ifs with h
    · simp [← h, mul_conj', ← Complex.ofReal_pow]
    · rfl
  simp_rw [horth] at hsum
  have hdiag := hsum.prod_fiberwise (fun n => hasSum_ite_eq' n ((2 * π) * ‖a n‖ ^ 2))
  have hscaled := hdiag.mul_left (2 * π)⁻¹
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  simpa only [Real.circleAverage_def, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hπ,
    one_mul, a, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr, mul_pow, ← pow_mul,
    Nat.mul_comm _ 2] using hscaled


private theorem polarDiskIntegral {g : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (closedBall 0 R)) :
    (∫ z in ball (0 : ℂ) R, g z) =
      ∫ r in (0 : ℝ)..R, (2 * π) * (r * Real.circleAverage g 0 r) := by
  let H (p : ℝ × ℝ) := p.1 * g (Complex.polarCoord.symm p)
  have hp (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    simp [circleMap, exp_mul_I]
  have hcont : ContinuousOn H (Icc 0 R ×ˢ Icc (-π) π) := by
    refine continuous_fst.continuousOn.mul (hg.comp ?_ ?_)
    · exact (Real.circleMap.continuous (c := (0 : ℂ))).continuousOn.congr (fun p _ => hp p)
    · intro p h
      rw [mem_closedBall, dist_zero_right, norm_polarCoord_symm, abs_of_nonneg h.1.1]
      exact h.1.2
  have hint := (hcont.integrableOn_compact (μ := volume)
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  calc
    (∫ p in Complex.polarCoord.target,
        p.1 • ((ball (0 : ℂ) R).indicator g) (Complex.polarCoord.symm p)) =
        ∫ p in Ioo 0 R ×ˢ Ioo (-π) π, H p := by
      rw [Complex.polarCoord_target]
      have he : Ioi (0 : ℝ) ×ˢ Ioo (-π) π ∩ {p : ℝ × ℝ | p.1 < R} =
          Ioo 0 R ×ˢ Ioo (-π) π := by
        ext p
        simp [and_assoc, and_left_comm, and_comm]
      rw [← he, ← setIntegral_indicator (measurableSet_lt measurable_fst measurable_const)]
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p h
      have hz : Complex.polarCoord.symm p ∈ ball (0 : ℂ) R ↔ p.1 < R := by
        rw [mem_ball, dist_zero_right, norm_polarCoord_symm, abs_of_pos h.1]
      simp only [indicator, hz, smul_eq_mul, H, mem_ofPred_eq]
      split <;> simp_all
    _ = ∫ r in (0 : ℝ)..R, (2 * π) * (r * Real.circleAverage g 0 r) := by
      rw [Measure.volume_eq_prod, setIntegral_prod H (by rwa [← Measure.volume_eq_prod])]
      rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r _
      change (∫ t in Ioo (-π) π, r * g (Complex.polarCoord.symm (r, t))) = _
      simp_rw [hp]
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [Real.pi_pos])]
      rw [Real.circleAverage_eq_integral_add (η := -π), smul_eq_mul]
      have he : 2 * π + -π = π := by ring_nf
      rw [intervalIntegral.integral_comp_add_right (fun t => g (circleMap 0 r t)) (-π),
        zero_add, he]
      field_simp [Real.pi_ne_zero]

private theorem taylorCoeff_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeff (deriv f) n = (n + 1 : ℂ) * taylorCoeff f (n + 1) := by
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn' : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [taylorCoeff, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

/-- Integrating a finite partial sum for the derivative gives a lower bound
for the area of the image disk. -/
private theorem weightedTaylorSum_le {f : ℂ → ℂ}
    (hf : DiskSpec.UnivalentOn DiskSpec.unitDisk f)
    (hm : MapsTo f DiskSpec.unitDisk DiskSpec.unitDisk)
    (R : ℝ) (hR : 0 < R) (h1 : R < 1) (S : Finset ℕ) :
    ∑ n ∈ S, ((n : ℝ) + 1) * ‖taylorCoeff f (n + 1)‖ ^ 2 * R ^ (2 * (n + 1)) ≤ 1 := by
  have hdiff : DifferentiableOn ℂ f (ball 0 1) :=
    fun z hz => (hf.1.2 z hz).differentiableWithinAt
  have hderiv := hdiff.deriv (isOpen_ball : IsOpen (ball (0 : ℂ) 1))
  have hsub : ball (0 : ℂ) R ⊆ DiskSpec.unitDisk := ball_subset_ball h1.le
  have hvol : volume (f '' ball 0 R) ≤ ENNReal.ofReal π := by
    calc
      _ ≤ volume (ball (0 : ℂ) 1) := measure_mono ((hm.mono_left hsub).image_subset)
      _ = _ := by rw [Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
        ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  let g (z : ℂ) := ‖deriv f z‖ ^ 2
  have hg : ContinuousOn g (closedBall 0 R) :=
    ((hderiv.continuousOn.norm).pow 2).mono (closedBall_subset_ball h1)
  have hint := (hg.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : ℂ) R)).mono_set
    ball_subset_closedBall
  have harea : (∫ z in ball (0 : ℂ) R, g z) ≤ π := by
    rw [D12Complex.ConformalArea.area DiskSpec.unitDisk (ball 0 R) f
      hf.1 hf.2 isOpen_ball.measurableSet.nullMeasurableSet hsub] at hvol
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg ‖deriv f z‖)
      hint.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
      (ENNReal.toReal_ofReal Real.pi_nonneg)
  rw [polarDiskIntegral hR hg] at harea
  let P (n : ℕ) (r : ℝ) := (2 * π * ‖taylorCoeff (deriv f) n‖ ^ 2) * r ^ (2 * n + 1)
  have hinner : ContinuousOn (fun r => (2 * π) * (r * Real.circleAverage g 0 r)) (Icc 0 R) := by
    refine continuousOn_const.mul (continuous_id.continuousOn.mul
      (Real.ContinuousOn.circleAverage (hg.mono ?_) (fun _ hr => hr.1)))
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    simpa using hz.2
  have hle : (∫ r in (0 : ℝ)..R, ∑ n ∈ S, P n r) ≤ π := by
    apply le_trans (intervalIntegral.integral_mono_on hR.le
      (Continuous.intervalIntegrable (by dsimp [P]; fun_prop) _ _)
      (hinner.intervalIntegrable_of_Icc hR.le) ?_) harea
    intro r hr
    have hs := circleMeanTaylor hderiv hr.1 (hr.2.trans_lt h1)
    have hfinite := hs.summable.sum_le_tsum S
      (fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _))
    rw [hs.tsum_eq] at hfinite
    change _ ≤ Real.circleAverage g 0 r at hfinite
    have hP (n : ℕ) :
        P n r = (2 * π * r) * (‖taylorCoeff (deriv f) n‖ ^ 2 * r ^ (2 * n)) := by
      dsimp [P]
      rw [pow_succ]
      ring_nf
    simp_rw [hP, ← Finset.mul_sum]
    convert mul_le_mul_of_nonneg_left hfinite
      (mul_nonneg Real.two_pi_pos.le hr.1) using 1
    ring_nf
  rw [intervalIntegral.integral_finsetSum] at hle
  · have hP (n : ℕ) :
        (∫ r in (0 : ℝ)..R, P n r) =
          π * (((n : ℝ) + 1) * ‖taylorCoeff f (n + 1)‖ ^ 2 * R ^ (2 * (n + 1))) := by
      simp only [P, intervalIntegral.integral_const_mul, integral_pow, taylorCoeff_deriv,
        norm_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, zero_pow (by omega : 2 * (n + 1) ≠ 0),
        sub_zero, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
          simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
            using Complex.norm_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      field_simp
      ring_nf
    simp_rw [hP, ← Finset.mul_sum] at hle
    exact (mul_le_mul_iff_right₀ Real.pi_pos).mp (by simpa using hle)
  · intro n _
    exact Continuous.intervalIntegrable (by dsimp [P]; fun_prop) _ _


theorem innerRotation : InnerRotationSpec.innerRotation_type := by
  intro f hf hm h0 hmean
  have hd : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    fun z hz => (hf.1.2 z hz).differentiableWithinAt
  let u (n : ℕ) := ‖taylorCoeff f (n + 1)‖ ^ 2
  let w (n : ℕ) := ((n : ℝ) + 1) * u n
  have hpos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := by
    have h : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioi (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact h.and eventually_mem_nhdsWithin
  have hwFin (S : Finset ℕ) : ∑ n ∈ S, w n ≤ 1 := by
    have hc : Continuous (fun r : ℝ => ∑ n ∈ S, w n * r ^ (2 * (n + 1))) :=
      continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_id.pow _)
    have ht := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    have hb := le_of_tendsto ht (hpos.mono fun r hr => weightedTaylorSum_le hf hm r hr.1 hr.2 S)
    simpa using hb
  have hw0 (n : ℕ) : 0 ≤ w n := by dsimp [w, u]; positivity
  have hw : Summable w := summable_of_sum_range_le hw0 (fun N => hwFin (Finset.range N))
  have hwle : ∑' n, w n ≤ 1 := Real.tsum_le_of_sum_le hw0 hwFin
  have huw (n : ℕ) : u n ≤ w n := by
    dsimp [u, w]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg hn (sq_nonneg ‖taylorCoeff f (n + 1)‖)]
  have hu : Summable u := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) huw hw
  have ha0 : taylorCoeff f 0 = 0 := by simp [taylorCoeff, h0]
  have hu1 : 1 ≤ ∑' n, u n := by
    apply le_of_tendsto hmean
    filter_upwards [hpos] with r hr
    have hs := circleMeanTaylor hd hr.1.le hr.2
    rw [← add_zero (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r)]
    have hs' : HasSum (fun n => u n * r ^ (2 * (n + 1)))
        (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
      apply (hasSum_nat_add_iff (f := fun n => ‖taylorCoeff f n‖ ^ 2 * r ^ (2 * n)) 1).2
      simpa [u, ha0] using hs
    rw [add_zero, ← hs'.tsum_eq]
    exact Summable.tsum_le_tsum (fun n => by
      have hp : r ^ (2 * (n + 1)) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
      simpa using mul_le_mul_of_nonneg_left hp (sq_nonneg ‖taylorCoeff f (n + 1)‖))
        hs'.summable hu
  -- The unweighted sum is at least one, and the weighted sum is at most one.
  -- Their nonnegative termwise differences must therefore all vanish.
  have hdif (n : ℕ) : w n - u n = 0 := by
    have h := (hw.sub hu).le_tsum n (fun j _ => sub_nonneg.mpr (huw j))
    rw [hw.tsum_sub hu] at h
    exact le_antisymm (by linarith) (sub_nonneg.mpr (huw n))
  have haz (k : ℕ) (hk : k ≠ 1) : taylorCoeff f k = 0 := by
    cases k with
    | zero => exact ha0
    | succ n =>
      have hn : 0 < (n : ℝ) := by
        exact_mod_cast (show 0 < n by omega)
      have hnz : (n : ℝ) * ‖taylorCoeff f (n + 1)‖ ^ 2 = 0 := by
        simpa [w, u, add_mul] using hdif n
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Or.resolve_left (mul_eq_zero.mp hnz) hn.ne'))
  have huv : ∑' n, u n = ‖taylorCoeff f 1‖ ^ 2 := by
    rw [tsum_eq_single 0]
    intro n hn
    simp [u, haz (n + 1) (by omega)]
  have hule := Summable.tsum_le_tsum huw hu hw
  have hnorm : ‖taylorCoeff f 1‖ = 1 := by
    rw [huv] at hu1 hule
    nlinarith [norm_nonneg (taylorCoeff f 1)]
  refine ⟨taylorCoeff f 1, hnorm, ?_⟩
  intro z hz
  have hz' : ‖z‖ < 1 := by
    change z ∈ ball (0 : ℂ) 1 at hz
    simpa [mem_ball, dist_zero_right] using hz
  rw [← (taylorHasSum hd hz').tsum_eq, tsum_eq_single 1]
  · simp
  · intro k hk
    simp [haz k hk]

end YeChenII
