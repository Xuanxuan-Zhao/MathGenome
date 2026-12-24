import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.VelocityDerivative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff ComplexConjugate
open Specs.YeChenExp.VelocityDerivative (velocityCircleAverage_bound_type
  velocityCircleAverage_tendsto_type velocity_hasWeakDbar_type)

namespace YeChenExp

abbrev velocityCircleAverage := Specs.YeChenExp.VelocityDerivative.velocityCircleAverage

private def circlePhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

private theorem continuous_circlePhase : Continuous circlePhase := by
  unfold circlePhase
  fun_prop

private theorem norm_circlePhase (t : ℝ) : ‖circlePhase t‖ = 1 := by
  simp [circlePhase, Complex.norm_exp]

private theorem integral_circlePhase :
    (∫ t in (0 : ℝ)..2 * Real.pi, circlePhase t) = 0 := by
  simp only [circlePhase, mul_comm _ I]
  rw [integral_exp_mul_complex I_ne_zero]
  have h : I * ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * I := by push_cast; ring
  rw [h]
  simp

private theorem integral_circlePhase_sq :
    (∫ t in (0 : ℝ)..2 * Real.pi, circlePhase t ^ 2) = 0 := by
  have he (t : ℝ) : circlePhase t ^ 2 = Complex.exp ((2 * I) * (t : ℂ)) := by
    rw [pow_two, circlePhase, ← Complex.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex (mul_ne_zero two_ne_zero I_ne_zero)]
  have h : (2 * I) * ((2 * Real.pi : ℝ) : ℂ) = 2 * ((2 * Real.pi : ℝ) : ℂ) * I := by ring
  rw [h, two_mul, add_mul, Complex.exp_add]
  simp [Complex.exp_mul_I]

theorem velocityCircleAverage_bound : velocityCircleAverage_bound_type := by
  intro V C hV hC hchord z r hr
  -- Subtract the complex affine interpolant through the center and the point at angle zero.
  let a : ℂ := (V (z + (r : ℂ)) - V z) / (r : ℂ)
  let A : ℝ → ℂ := fun t => circlePhase t * (V z + a * ((r : ℂ) * circlePhase t))
  let F : ℝ → ℂ := fun t => circlePhase t * V (z + (r : ℂ) * circlePhase t)
  have hA : Continuous A :=
    continuous_circlePhase.mul (continuous_const.add (continuous_const.mul
      (continuous_const.mul continuous_circlePhase)))
  have hF : Continuous F :=
    continuous_circlePhase.mul (hV.comp (continuous_const.add
      (continuous_const.mul continuous_circlePhase)))
  have hAz : (∫ t in (0 : ℝ)..2 * Real.pi, A t) = 0 := by
    have he (t : ℝ) : A t = V z * circlePhase t + (a * (r : ℂ)) * circlePhase t ^ 2 := by
      dsimp [A]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_add (f := fun t => V z * circlePhase t)
      (g := fun t => (a * (r : ℂ)) * circlePhase t ^ 2)
      ((continuous_const.mul continuous_circlePhase).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_circlePhase.pow 2)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_circlePhase, integral_circlePhase_sq]
    simp
  have hp (t : ℝ) : ‖(r : ℂ) * circlePhase t‖ = r := by
    simp [norm_circlePhase, abs_of_pos hr]
  have hb (t : ℝ) : ‖F t - A t‖ ≤ C * r := by
    have h := hchord z (z + (r : ℂ)) (z + (r : ℂ) * circlePhase t)
    simp only [add_sub_cancel_left] at h
    have h' := h (by simpa [abs_of_pos hr] using hr) (by rw [hp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr])
    have hn : (r : ℂ) * circlePhase t ≠ 0 := by
      intro hz
      exact hr.ne' ((hp t).symm.trans (by rw [hz, norm_zero]))
    have he : F t - A t = circlePhase t *
        (((V (z + (r : ℂ) * circlePhase t) - V z) / ((r : ℂ) * circlePhase t) - a) *
          ((r : ℂ) * circlePhase t)) := by
      dsimp [F, A]
      rw [sub_mul, div_mul_cancel₀ _ hn]
      ring
    rw [he, norm_mul, norm_circlePhase, one_mul, norm_mul, hp]
    exact mul_le_mul_of_nonneg_right h' hr.le
  change ‖(∫ t in (0 : ℝ)..2 * Real.pi, F t) / _‖ ≤ C
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0)
    (b := 2 * Real.pi) (f := F - A) (C := C * r) (fun t _ => hb t)
  change ‖∫ t in (0 : ℝ)..2 * Real.pi, F t - A t‖ ≤ _ at hi
  rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hA.intervalIntegrable _ _),
    hAz, sub_zero, sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hi
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi * r),
    div_le_iff₀ (by positivity : 0 < 2 * Real.pi * r)]
  convert hi using 1
  ring

private theorem realLinear_phase_moment (L : ℂ →L[ℝ] ℂ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, circlePhase t * L (circlePhase t)) =
      (2 * Real.pi : ℝ) * wirtingerBar (L 1) (L I) := by
  let a := (L 1 - I * L I) / 2
  let b := wirtingerBar (L 1) (L I)
  have hdecomp (w : ℂ) : L w = a * w + b * conj w := by
    have hw : (w.re : ℝ) • (1 : ℂ) + w.im • I = w := by
      simp [Complex.real_smul]
    have hc : conj w = (w.re : ℂ) - (w.im : ℂ) * I := by
      apply Complex.ext <;> simp
    calc
      L w = L ((w.re : ℝ) • (1 : ℂ) + w.im • I) := congrArg L hw.symm
      _ = a * w + b * conj w := by
        rw [map_add, L.map_smul, L.map_smul]
        conv_rhs => rw [hc]; lhs; rhs; rw [← Complex.re_add_im w]
        simp only [Complex.real_smul, a, b,
          Specs.YeChenExp.WeakData.wirtingerBar]
        linear_combination (↑w.im * L I) * Complex.I_sq
  have hf (t : ℝ) : circlePhase t * L (circlePhase t) = a * circlePhase t ^ 2 + b := by
    rw [hdecomp, mul_add, ← mul_assoc, mul_comm (circlePhase t) a, mul_assoc,
      ← pow_two, ← mul_assoc, mul_comm (circlePhase t) b, mul_assoc,
      Complex.mul_conj', norm_circlePhase]
    simp
  simp_rw [hf]
  rw [intervalIntegral.integral_add (f := fun t => a * circlePhase t ^ 2)
    (g := fun _ => b) ((continuous_const.mul (continuous_circlePhase.pow 2)).intervalIntegrable _ _)
    (intervalIntegrable_const), intervalIntegral.integral_const_mul, integral_circlePhase_sq]
  simp [intervalIntegral.integral_const, Complex.real_smul, b]

private abbrev angleMeasure : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))

private abbrev circleProduct : Measure (ℂ × ℝ) :=
  planeArea.prod angleMeasure

private theorem integrable_circleProduct {F : ℂ × ℝ → ℂ} (hF : Continuous F)
    {K : Set ℂ} (hK : IsCompact K) (hzero : ∀ p, p.1 ∉ K → F p = 0) :
    Integrable F circleProduct := by
  let J := Ioc (0 : ℝ) (2 * Real.pi)
  have hin : IntegrableOn F (K ×ˢ J) (planeArea.prod volume) :=
    hF.continuousOn.integrableOn_of_subset_isCompact
      (hK.prod isCompact_Icc) (hK.measurableSet.prod measurableSet_Ioc)
      (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
      (measure_mono (Set.prod_mono Subset.rfl Ioc_subset_Icc_self) |>.trans_lt
        (hK.prod (isCompact_Icc (α := ℝ))).measure_lt_top).ne
  have hin' : IntegrableOn F (K ×ˢ (univ : Set ℝ)) circleProduct := by
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict_of_subset (subset_univ J)] using hin
  have hsub : Function.support F ⊆ K ×ˢ (univ : Set ℝ) := by
    intro p hp
    refine ⟨?_, mem_univ _⟩
    by_contra h
    exact hp (hzero p h)
  exact (integrableOn_iff_integrable_of_support_subset hsub).mp hin'

private theorem exists_support_closedBall {φ : ℂ → ℂ} (hc : HasCompactSupport φ) :
    ∃ R : ℝ, ∀ z, R < ‖z‖ → φ z = 0 := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨R, fun z hz => ?_⟩
  by_contra hn
  exact (not_le_of_gt hz) (by simpa [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport φ hn))

private def translatedTest (V φ : ℂ → ℂ) (r : ℝ) (p : ℂ × ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * circlePhase p.2 *
    (V p.1 * (r⁻¹ • (φ (p.1 + r • (-circlePhase p.2)) - φ p.1)))

/-- Move the spatial translation onto the test and subtract its zero angular mode. -/
private theorem circle_pairing_translate {V φ : ℂ → ℂ} (hV : Continuous V)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (r : ℝ) :
    (∫ z, velocityCircleAverage V r z * φ z ∂planeArea) =
      ∫ p, translatedTest V φ r p ∂circleProduct := by
  let a (t : ℝ) : ℂ := (r : ℂ) * circlePhase t
  let k (t : ℝ) : ℂ := circlePhase t / (((2 * Real.pi) * r : ℝ) : ℂ)
  let F (p : ℂ × ℝ) := k p.2 * (V (p.1 + a p.2) * φ p.1)
  let G (p : ℂ × ℝ) := k p.2 * (V p.1 * φ (p.1 - a p.2))
  let J (p : ℂ × ℝ) := k p.2 * (V p.1 * φ p.1)
  have hk : Continuous k := continuous_circlePhase.div_const _
  have ha : Continuous a := continuous_const.mul continuous_circlePhase
  have ha_norm (t : ℝ) : ‖a t‖ = |r| := by simp [a, norm_circlePhase, Real.norm_eq_abs]
  have hcontF : Continuous F := (hk.comp continuous_snd).mul
    ((hV.comp (continuous_fst.add (ha.comp continuous_snd))).mul (hφ.comp continuous_fst))
  have hcontG : Continuous G := (hk.comp continuous_snd).mul
    ((hV.comp continuous_fst).mul (hφ.comp (continuous_fst.sub (ha.comp continuous_snd))))
  have hcontJ : Continuous J := (hk.comp continuous_snd).mul
    ((hV.comp continuous_fst).mul (hφ.comp continuous_fst))
  obtain ⟨R, hR⟩ := exists_support_closedBall hc
  have hFi : Integrable F circleProduct :=
    integrable_circleProduct hcontF (isCompact_closedBall (0 : ℂ) R) (by
      intro p hp
      simp [F, hR p.1 (by simpa [Metric.mem_closedBall, dist_zero_right] using hp)])
  have hGi : Integrable G circleProduct :=
    integrable_circleProduct hcontG (isCompact_closedBall (0 : ℂ) (R + |r|)) (by
      intro p hp
      have hlt : R + |r| < ‖p.1‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hp
      have htri' := norm_add_le (p.1 - a p.2) (a p.2)
      rw [sub_add_cancel, ha_norm] at htri'
      simp [G, hR (p.1 - a p.2) (by linarith)])
  have hJi : Integrable J circleProduct :=
    integrable_circleProduct hcontJ (isCompact_closedBall (0 : ℂ) R) (by
      intro p hp
      simp [J, hR p.1 (by simpa [Metric.mem_closedBall, dist_zero_right] using hp)])
  have hFG : (∫ p, F p ∂circleProduct) = ∫ p, G p ∂circleProduct := by
    rw [integral_prod_symm F hFi, integral_prod_symm G hGi]
    congr 1 with t
    simpa only [F, G, add_sub_cancel_right] using
      (integral_add_right_eq_self (μ := planeArea)
        (fun z => k t * (V z * φ (z - a t))) (a t))
  have hJzero : (∫ p, J p ∂circleProduct) = 0 := by
    rw [integral_prod J hJi]
    have hzero : (∫ t, k t ∂angleMeasure) = 0 := by
      rw [← intervalIntegral.integral_of_le (show 0 ≤ 2 * Real.pi by positivity)]
      simp [k, div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_circlePhase]
    simp only [J, integral_mul_const, hzero, zero_mul, integral_zero]
  have hFpair : (∫ p, F p ∂circleProduct) =
      ∫ z, velocityCircleAverage V r z * φ z ∂planeArea := by
    rw [integral_prod F hFi]
    congr 1 with z
    simp only [velocityCircleAverage, Specs.YeChenExp.VelocityDerivative.velocityCircleAverage,
      intervalIntegral.integral_of_le (show 0 ≤ 2 * Real.pi by positivity)]
    unfold F k a
    rw [div_eq_mul_inv, ← integral_mul_const, ← integral_mul_const]
    congr 1 with t
    change _ = circlePhase t * V (z + (r : ℂ) * circlePhase t) * _ * _
    rw [div_eq_mul_inv]
    ring
  have hGJ : translatedTest V φ r = G - J := by
    funext p
    simp only [translatedTest, G, J, a, k, Pi.sub_apply, Complex.real_smul, ofReal_inv,
      mul_neg, ← sub_eq_add_neg, ofReal_mul, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [← hFpair, hFG, hGJ]
  change _ = ∫ p, G p - J p ∂circleProduct
  rw [integral_sub hGi hJi, hJzero, sub_zero]


theorem velocityCircleAverage_tendsto : velocityCircleAverage_tendsto_type := by
  intro V φ hV htest
  obtain ⟨hφ, hc, _⟩ := htest
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hD : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hD.bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  let L : ℝ≥0 := ⟨M, (norm_nonneg _).trans (hM 0)⟩
  have hlip : LipschitzWith L φ := lipschitzWith_of_nnnorm_fderiv_le hdiff hM
  let k : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹
  let H (p : ℂ × ℝ) := k * circlePhase p.2 *
    (V p.1 * (fderiv ℝ φ p.1) (-circlePhase p.2))
  have hH : Continuous H :=
    (continuous_const.mul (continuous_circlePhase.comp continuous_snd)).mul
      ((hV.comp continuous_fst).mul
        ((hD.comp continuous_fst).clm_apply (continuous_circlePhase.comp continuous_snd).neg))
  have hHi : Integrable H circleProduct :=
    integrable_circleProduct hH hc (by
      intro p hp
      simp [H, fderiv_of_notMem_tsupport ℝ hp])
  have hlimit : (∫ p, H p ∂circleProduct) =
      -(∫ z, V z * wirtingerBar ((fderiv ℝ φ z) 1) ((fderiv ℝ φ z) I) ∂planeArea) := by
    rw [integral_prod H hHi, ← integral_neg]
    congr 1 with z
    have he (t : ℝ) : H (z,t) = (-(k * V z)) * (circlePhase t * (fderiv ℝ φ z) (circlePhase t)) := by
      simp only [H, map_neg]
      ring
    simp_rw [he, integral_const_mul, ← intervalIntegral.integral_of_le
      (show 0 ≤ 2 * Real.pi by positivity), realLinear_phase_moment]
    dsimp [k]
    have hn : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    field_simp
  simp_rw [circle_pairing_translate hV hφ.continuous hc]
  rw [← hlimit]
  -- For radii at most one, all the translated difference quotients have a common support bound.
  let K := Metric.cthickening 1 (tsupport φ)
  have hK : IsCompact K := hc.cthickening
  let B (p : ℂ × ℝ) := (K ×ˢ (univ : Set ℝ)).indicator
    (fun p => ‖k‖ * ‖V p.1‖ * (L : ℝ)) p
  apply tendsto_integral_filter_of_dominated_convergence B
  · filter_upwards with r
    have hm : Continuous (translatedTest V φ r) := by
      unfold translatedTest
      exact (continuous_const.mul (continuous_circlePhase.comp continuous_snd)).mul
        ((hV.comp continuous_fst).mul ((continuous_const (y := r⁻¹)).smul
          ((hφ.continuous.comp (continuous_fst.add ((continuous_const (y := r)).smul
            (continuous_circlePhase.comp continuous_snd).neg))).sub
              (hφ.continuous.comp continuous_fst))))
    exact hm.aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    filter_upwards with p
    have hr' : 0 < r := hr.1
    by_cases hp : p.1 ∈ K
    · rw [show B p = ‖k‖ * ‖V p.1‖ * (L : ℝ) from indicator_of_mem (show p ∈ K ×ˢ (univ : Set ℝ) from ⟨hp, mem_univ _⟩) _]
      have h := hlip.norm_sub_le (p.1 + r • (-circlePhase p.2)) p.1
      simp only [add_sub_cancel_left, norm_smul, norm_neg, norm_circlePhase,
        mul_one, Real.norm_eq_abs, abs_of_pos hr'] at h
      simp only [translatedTest, ← show k = ((2 * Real.pi : ℝ) : ℂ)⁻¹ from rfl,
        norm_mul, norm_smul, norm_circlePhase, mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr')]
      calc
        ‖k‖ * (‖V p.1‖ * (r⁻¹ * ‖φ (p.1 + r • (-circlePhase p.2)) - φ p.1‖)) ≤
            ‖k‖ * (‖V p.1‖ * (r⁻¹ * ((L : ℝ) * r))) := by gcongr
        _ = ‖k‖ * ‖V p.1‖ * (L : ℝ) := by field_simp
    · have hz : φ p.1 = 0 := by
        by_contra hn
        exact hp (Metric.self_subset_cthickening _ (subset_tsupport φ hn))
      have hs : φ (p.1 + r • (-circlePhase p.2)) = 0 := by
        by_contra hn
        apply hp
        apply Metric.mem_cthickening_of_dist_le _ _ 1 (tsupport φ) (subset_tsupport φ hn)
        simpa [dist_eq_norm, norm_smul, norm_circlePhase, abs_of_pos hr'] using hr.2
      rw [translatedTest, hs, hz]
      simp [B, hp]
  · rw [show B = (K ×ˢ (univ : Set ℝ)).indicator _ from rfl, integrable_indicator_iff (hK.measurableSet.prod MeasurableSet.univ)]
    have hi : IntegrableOn (fun p : ℂ × ℝ => ‖k‖ * ‖V p.1‖ * (L : ℝ))
        (K ×ˢ Ioc (0 : ℝ) (2 * Real.pi)) (planeArea.prod volume) :=
      (continuous_const.mul ((hV.comp continuous_fst).norm)).mul continuous_const
        |>.continuousOn.integrableOn_of_subset_isCompact
          (hK.prod isCompact_Icc) (hK.measurableSet.prod measurableSet_Ioc)
          (Set.prod_mono Subset.rfl Ioc_subset_Icc_self) (measure_mono (Set.prod_mono Subset.rfl Ioc_subset_Icc_self) |>.trans_lt
        (hK.prod (isCompact_Icc (α := ℝ))).measure_lt_top).ne
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict_of_subset (subset_univ (Ioc (0 : ℝ) (2 * Real.pi)))] using hi
  · filter_upwards with p
    have hd := ((hdiff p.1).hasFDerivAt.hasLineDerivAt (-circlePhase p.2)).tendsto_slope_zero_right
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul hd)


/-- On a finite measure space, take a weak cluster point through the dual of `L²`.
The uniform bound persists by testing on the set where the limit would exceed it. -/
private theorem weak_limit_of_uniform_bound {μ : Measure ℂ} [IsFiniteMeasure μ]
    {f : ℝ → ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hm : ∀ r, Measurable (f r))
    (hb : ∀ r > 0, ∀ z, ‖f r z‖ ≤ C) :
    ∃ (ν : ℂ → ℂ) (u : Ultrafilter ℝ), Measurable ν ∧
      (∀ᵐ z ∂μ, ‖ν z‖ ≤ C) ∧ (↑u : Filter ℝ) ≤ 𝓝[>] 0 ∧
      ∀ g : ℂ → ℂ, MemLp g 2 μ →
        Tendsto (fun r => ∫ z, f r z * g z ∂μ) (u : Filter ℝ)
          (𝓝 (∫ z, ν z * g z ∂μ)) := by
  let E := Lp ℂ 2 μ
  let q (r : ℝ) (z : ℂ) := if 0 < r then conj (f r z) else 0
  have hq_meas (r : ℝ) : AEStronglyMeasurable (q r) μ := by
    by_cases hr : 0 < r
    · simpa only [q, hr, ite_true, Function.comp_def] using
        (continuous_conj.measurable.comp (hm r)).aestronglyMeasurable
    · simpa only [q, hr, ite_false] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℂ => (0 : ℂ)) μ)
  have hq_bound (r : ℝ) : ∀ᵐ z ∂μ, ‖q r z‖ ≤ C := by
    filter_upwards with z
    by_cases hr : 0 < r <;> simp [q, hr, hb, hC]
  have hq (r : ℝ) : MemLp (q r) 2 μ := MemLp.of_bound (hq_meas r) C (hq_bound r)
  let W (r : ℝ) : WeakDual ℂ E :=
    StrongDual.toWeakDual (InnerProductSpace.toDual ℂ E ((hq r).toLp (q r)))
  let R := ((μ univ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal C).toReal
  have hW (r : ℝ) : W r ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) R := by
    change WeakDual.toStrongDual (W r) ∈ Metric.closedBall (0 : StrongDual ℂ E) R
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℂ E ((hq r).toLp (q r))‖ ≤ R
    rw [(InnerProductSpace.toDual ℂ E).norm_map, Lp.norm_toLp]
    exact ENNReal.toReal_mono (by dsimp [R]; finiteness)
      (eLpNorm_le_of_ae_bound (hq_meas r) (hq_bound r))
  have hcompact := WeakDual.isCompact_closedBall (0 : StrongDual ℂ E) R
  obtain ⟨w, _, hw⟩ := hcompact.exists_mapClusterPt (f := 𝓝[>] (0 : ℝ)) (u := W)
    (by
      rw [le_principal_iff, Filter.mem_map]
      exact Eventually.of_forall hW)
  obtain ⟨u, hu, hwu⟩ := mapClusterPt_iff_ultrafilter.mp hw
  let y := (InnerProductSpace.toDual ℂ E).symm (WeakDual.toStrongDual w)
  let ν (z : ℂ) := conj (y z)
  have hνm : Measurable ν := continuous_conj.measurable.comp (Lp.stronglyMeasurable y).measurable
  have hνL : MemLp ν 2 μ := (Lp.memLp y).of_le hνm.aestronglyMeasurable
    (Eventually.of_forall fun z => by simp [ν])
  have hlim (g : ℂ → ℂ) (hg : MemLp g 2 μ) :
      Tendsto (fun r => ∫ z, f r z * g z ∂μ) (u : Filter ℝ) (𝓝 (∫ z, ν z * g z ∂μ)) := by
    let G : E := hg.toLp g
    have hval : w G = ∫ z, ν z * g z ∂μ := by
      change WeakDual.toStrongDual w G = _
      rw [← (InnerProductSpace.toDual ℂ E).apply_symm_apply (WeakDual.toStrongDual w),
        InnerProductSpace.toDual_apply_apply, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with z hz
      rw [show G z = g z from hz, RCLike.inner_apply']
    rw [← hval]
    apply ((WeakDual.eval_continuous G).continuousAt.tendsto.comp hwu).congr'
    filter_upwards [hu self_mem_nhdsWithin] with r hr
    change W r G = _
    rw [show W r G = InnerProductSpace.toDual ℂ E ((hq r).toLp (q r)) G from rfl,
      InnerProductSpace.toDual_apply_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hq r).coeFn_toLp, hg.coeFn_toLp] with z hz hz'
    rw [hz, show G z = g z from hz', RCLike.inner_apply']
    simp [q, show 0 < r from hr]
  have hL1 (g : ℂ → ℂ) (hg : MemLp g 2 μ) :
      ‖∫ z, ν z * g z ∂μ‖ ≤ C * ∫ z, ‖g z‖ ∂μ := by
    refine le_of_tendsto (hlim g hg).norm ?_
    filter_upwards [hu self_mem_nhdsWithin] with r hr
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le ((hg.integrable (by norm_num)).norm.const_mul C)
    exact Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb r hr z) (norm_nonneg _)
  refine ⟨ν, u, hνm, ?_, hu, hlim⟩
  let s := {z | C < ‖ν z‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hνm.norm
  let g := s.indicator (fun z => conj (ν z))
  have hg : MemLp g 2 μ := hνL.of_le
    ((continuous_conj.measurable.comp hνm).indicator hs).aestronglyMeasurable
    (Eventually.of_forall fun z => by by_cases hz : z ∈ s <;> simp [g, hz])
  have hmul : Integrable (fun z => ν z * g z) μ := hνL.integrable_mul hg
  let d (z : ℂ) := (ν z * g z).re - C * ‖g z‖
  have hd (z : ℂ) : d z = s.indicator (fun z => ‖ν z‖ * (‖ν z‖ - C)) z := by
    by_cases hz : z ∈ s
    · simp only [d, g, indicator_of_mem hz, Complex.mul_conj', ← Complex.ofReal_pow, ofReal_re,
        Complex.norm_conj]
      ring
    · simp [d, g, hz]
  have hdi : Integrable d μ := hmul.re.sub ((hg.integrable (by norm_num)).norm.const_mul C)
  have hdn : ∀ z, 0 ≤ d z := by
    intro z
    rw [hd]
    apply indicator_nonneg
    intro x hx
    exact mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (le_of_lt hx))
  have hdz : (∫ z, d z ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hdn)
    rw [show (∫ z, d z ∂μ) = (∫ z, (ν z * g z).re ∂μ) - ∫ z, C * ‖g z‖ ∂μ
      from integral_sub hmul.re ((hg.integrable (by norm_num)).norm.const_mul C),
      integral_const_mul, sub_nonpos]
    have he : (∫ z, (ν z * g z).re ∂μ) = (∫ z, ν z * g z ∂μ).re :=
      integral_re hmul
    rw [he]
    exact (Complex.re_le_norm _).trans (hL1 g hg)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hdn hdi).mp hdz] with z hz
  by_contra! hz'
  have hzpos : 0 < ‖ν z‖ * (‖ν z‖ - C) :=
    mul_pos (hC.trans_lt hz') (sub_pos.mpr hz')
  have hzz : d z = 0 := hz
  rw [hd, indicator_of_mem (show z ∈ s from hz')] at hzz
  exact hzpos.ne' hzz


private theorem measurable_velocityCircleAverage {V : ℂ → ℂ} (hV : Continuous V) (r : ℝ) :
    Measurable (velocityCircleAverage V r) := by
  let F (p : ℂ × ℝ) := circlePhase p.2 * V (p.1 + (r : ℂ) * circlePhase p.2)
  have hF : Continuous F := (continuous_circlePhase.comp continuous_snd).mul
    (hV.comp (continuous_fst.add (continuous_const.mul (continuous_circlePhase.comp continuous_snd))))
  have hm : StronglyMeasurable (fun z => ∫ t, F (z,t) ∂angleMeasure) :=
    hF.stronglyMeasurable.integral_prod_right'
  have ha : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  change Measurable (fun z => (∫ t in (0 : ℝ)..2 * Real.pi, F (z,t)) /
    (((2 * Real.pi) * r : ℝ) : ℂ))
  simp only [intervalIntegral.integral_of_le ha]
  exact hm.measurable.div_const _

theorem velocity_hasWeakDbar : velocity_hasWeakDbar_type := by
  intro V C hV hC hchord
  -- A strictly positive Gaussian density gives a finite measure with the same null sets.
  let w : ℂ → ℝ≥0 := fun z => ⟨Real.exp (-‖z‖ ^ 2), (Real.exp_pos _).le⟩
  have hw : Continuous w := by
    apply Continuous.subtype_mk
    change Continuous (fun z : ℂ => Real.exp (-‖z‖ ^ 2))
    fun_prop
  have hwpos (z : ℂ) : 0 < (w z : ℝ) := Real.exp_pos _
  let μ := planeArea.withDensity (fun z => (w z : ℝ≥0∞))
  have hawi : Integrable (fun z => (w z : ℝ)) planeArea := by
    have hh := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (1 : ℂ)) (by norm_num) 0 (0 : ℂ)
    convert hh.norm using 1
    ext z
    change Real.exp (-‖z‖ ^ 2) = _
    simp [← Complex.ofReal_pow, ← Complex.ofReal_neg]
  have : IsFiniteMeasure μ := by
    apply isFiniteMeasure_withDensity
    have he := ofReal_integral_eq_lintegral_ofReal hawi
      (Eventually.of_forall fun z => (hwpos z).le)
    simp only [ENNReal.ofReal_coe_nnreal] at he
    rw [← he]
    exact ENNReal.ofReal_ne_top
  have hac : planeArea ≪ μ := withDensity_absolutelyContinuous'
    hw.measurable.coe_nnreal_ennreal.aemeasurable
    (Eventually.of_forall fun z => by simpa using (hwpos z).ne')
  obtain ⟨ν, u, hνm, hνb, hu, hlim⟩ := weak_limit_of_uniform_bound (μ := μ) hC
    (measurable_velocityCircleAverage hV)
    (fun r hr z => velocityCircleAverage_bound V C hV hC hchord z r hr)
  have hbound := hac.ae_le hνb
  have hmem : MemLp ν ∞ planeArea := memLp_top_of_bound hνm.aestronglyMeasurable C hbound
  refine ⟨ν, hmem, hbound, isOpen_univ,
    locallyIntegrableOn_univ.mpr hV.locallyIntegrable,
    locallyIntegrableOn_univ.mpr (hmem.locallyIntegrable le_top), ?_⟩
  intro φ hφ
  let g (z : ℂ) := φ z / ((w z : ℝ) : ℂ)
  have hn (z : ℂ) : ((w z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hwpos z).ne'
  have hcg : Continuous g := hφ.1.continuous.div (continuous_ofReal.comp hw.subtype_val) hn
  have hkg : HasCompactSupport g := by
    change HasCompactSupport (fun z => φ z / ((w z : ℝ) : ℂ))
    simp_rw [div_eq_mul_inv]
    exact hφ.2.1.mul_right (f' := fun z => ((w z : ℝ) : ℂ)⁻¹)
  have hchange (F : ℂ → ℂ) : (∫ z, F z * g z ∂μ) = ∫ z, F z * φ z ∂planeArea := by
    rw [integral_withDensity_eq_integral_smul hw.measurable]
    congr 1 with z
    simp only [NNReal.smul_def, Complex.real_smul, g]
    field_simp [hn z]
  have hweak := hlim g (hcg.memLp_of_hasCompactSupport hkg)
  simp_rw [hchange] at hweak
  have ht := (velocityCircleAverage_tendsto V φ hV hφ).mono_left hu
  simp only [Measure.restrict_univ]
  exact tendsto_nhds_unique hweak ht

end YeChenExp
