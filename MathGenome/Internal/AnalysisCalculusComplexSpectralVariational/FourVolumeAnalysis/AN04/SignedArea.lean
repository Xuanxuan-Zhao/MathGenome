import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SignedArea
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.AreaKernel
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Metric Set Real Filter
open scoped ComplexConjugate MeasureTheory

namespace FourVolumeAnalysis.AN04.SignedArea

theorem diskKernelBound : Expected.diskKernelBound := by
  intro M z hz
  have hp : 0 < 2 * M := by linarith [norm_nonneg z]
  have hs : ball (0 : ℂ) M ⊆ ball z (2 * M) := by
    intro a ha
    rw [mem_ball, dist_zero_right] at ha
    rw [mem_ball, dist_eq_norm]
    exact (norm_sub_le a z).trans_lt (by linarith)
  have hi := AreaKernel.integrableOn_inv_norm_sub_ball z _ hp
  constructor
  · unfold IntegrableOn
    apply (integrable_norm_iff (by apply Measurable.aestronglyMeasurable; fun_prop)).mp
    simp only [norm_inv, norm_sub_rev z]
    exact hi.mono_set hs
  · simp_rw [norm_sub_rev z]
    rw [← AreaKernel.integral_inv_norm_sub_ball z _ hp]
    exact setIntegral_mono_set hi (ae_of_all _ fun a => by positivity) hs.eventuallyLE

theorem curveTraceNull : Expected.curveTraceNull := by
  intro w hw
  obtain ⟨K, hK⟩ := hw.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  have hd := hK.dimH_image_le.trans (dimH_mono (subset_univ _))
  rw [Real.dimH_univ] at hd
  have hac : (volume : Measure ℂ) ≪ Measure.hausdorffMeasure 2 := by
    simpa only [Complex.finrank_real_complex, Nat.cast_ofNat] using
      (Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure ℂ)
        (Measure.hausdorffMeasure (Module.finrank ℝ ℂ)))
  exact measure_zero_of_dimH_lt (d := 2) hac (hd.trans_lt (by norm_num))

private theorem angular (z : ℂ) (r : ℝ) (hr : 0 < r) (hne : r ≠ ‖z‖) :
    circleAverage (fun a => (z - a)⁻¹) 0 r = if r < ‖z‖ then z⁻¹ else 0 := by
  split
  next h =>
    have hd : DifferentiableOn ℂ (fun a : ℂ => (z - a)⁻¹) (closure (ball 0 |r|)) := by
      rw [abs_of_pos hr, closure_ball _ hr.ne']
      apply DifferentiableOn.inv ((differentiableOn_const z).sub differentiableOn_id)
      intro a ha
      rw [mem_closedBall, dist_zero_right] at ha
      change z - a ≠ 0
      exact sub_ne_zero.mpr (fun e => h.not_ge (e.symm ▸ ha))
    simpa using hd.diffContOnCl.circleAverage (R := r)
  next h =>
    have hz := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
    let f := fun a : ℂ => a / (conj z * a - (r : ℂ)^2)
    have hd : DifferentiableOn ℂ f (closure (ball 0 |r|)) := by
      rw [abs_of_pos hr, closure_ball _ hr.ne']
      apply differentiableOn_id.div (((differentiableOn_const (conj z)).mul differentiableOn_id).sub
        (differentiableOn_const _))
      intro a ha
      rw [mem_closedBall, dist_zero_right] at ha
      change conj z * a - (r : ℂ)^2 ≠ 0
      apply sub_ne_zero.mpr
      apply ne_of_apply_ne norm
      simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, sq]
      exact ne_of_lt ((mul_le_mul_of_nonneg_left ha (norm_nonneg z)).trans_lt
        (mul_lt_mul_of_pos_right hz hr))
    have hf : CircleIntegrable f 0 r := by
      apply ContinuousOn.circleIntegrable hr.le
      apply hd.continuousOn.mono
      rw [abs_of_pos hr, closure_ball _ hr.ne']
      exact sphere_subset_closedBall
    conv_rhs => rw [show (0 : ℂ) = Complex.conjCLE.toContinuousLinearMap (circleAverage f 0 r) by
          rw [hd.diffContOnCl.circleAverage (R := r)]; simp [f],
        ← Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm hf]
    apply circleAverage_congr_sphere
    intro a ha
    rw [mem_sphere, dist_zero_right, abs_of_pos hr] at ha
    change (z - a)⁻¹ = conj (a / (conj z * a - (r : ℂ)^2))
    have hn : conj a ≠ 0 := by simp [show a ≠ 0 from norm_ne_zero_iff.mp (ha.trans_ne hr.ne')]
    rw [map_div₀, map_sub, map_mul, starRingEnd_self_apply, map_pow, Complex.conj_ofReal,
      show (r : ℂ)^2 = a * conj a by
        rw [Complex.mul_conj, ← Complex.sq_norm, ha, Complex.ofReal_pow],
      ← sub_mul, div_mul_eq_div_div, div_right_comm, div_self hn, one_div]

private theorem angularIntegral (f : ℂ → ℂ) (r : ℝ) :
    (∫ θ in Ioo (-π) π, f (Complex.polarCoord.symm (r, θ))) =
      (2 * π) • circleAverage f 0 r := by
  rw [circleAverage_eq_integral_add (-π), smul_inv_smul₀ two_pi_pos.ne',
    intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 r θ)),
    zero_add, show 2 * π + -π = π by ring, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_ofReal_mul_I]

private theorem polar (f : ℂ → ℂ) (hm : Measurable f) (hi : Integrable f) :
    (∫ a, f a) = ∫ r in Ioi (0 : ℝ), r • (2 * π) • circleAverage f 0 r := by
  let g := fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)
  have hg : IntegrableOn g Complex.polarCoord.target := by
    constructor
    · apply Measurable.aestronglyMeasurable
      simp only [g, Complex.polarCoord_symm_apply]
      fun_prop
    · have h := hi.hasFiniteIntegral
      unfold HasFiniteIntegral at *
      rw [← Complex.lintegral_comp_polarCoord_symm] at h
      apply lt_of_eq_of_lt _ h
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (Complex.polarCoord.open_target.measurableSet)] with p hp
      have hp' : 0 < p.1 := hp.1
      simp only [g, enorm_smul, Real.enorm_eq_ofReal hp'.le, smul_eq_mul]
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
  rw [Complex.polarCoord_target, Measure.volume_eq_prod] at hg
  rw [setIntegral_prod g hg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  simp only [g, integral_smul, angularIntegral]

theorem diskKernelIntegral : Expected.diskKernelIntegral := by
  intro M z hz
  let f := (ball (0 : ℂ) M).indicator (fun a => (z - a)⁻¹)
  have hm : Measurable f := Measurable.indicator (by fun_prop) measurableSet_ball
  have hi : Integrable f := (diskKernelBound M z hz).1.integrable_indicator measurableSet_ball
  rw [← integral_indicator measurableSet_ball, polar f hm hi]
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Iio ‖z‖).indicator
        (fun u : ℝ => u • (2 * π) • z⁻¹) r := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (show ∀ᵐ r : ℝ, r ≠ ‖z‖ from by simp [ae_iff])] with r hr hne
      have hp : 0 < r := hr
      by_cases h : r < M
      · have he : circleAverage f 0 r = circleAverage (fun a => (z - a)⁻¹) 0 r := by
          apply circleAverage_congr_sphere
          intro a ha
          rw [mem_sphere, abs_of_pos hp] at ha
          exact indicator_of_mem (mem_ball.mpr (ha.trans_lt h)) _
        rw [he, angular z r hp hne]
        simp only [indicator, mem_Iio]
        split <;> simp
      · have he : circleAverage f 0 r = circleAverage (fun _ => (0 : ℂ)) 0 r := by
          apply circleAverage_congr_sphere
          intro a ha
          rw [mem_sphere, abs_of_pos hp] at ha
          exact indicator_of_notMem (fun hh => h (ha ▸ mem_ball.mp hh)) _
        rw [he, indicator_of_notMem (show r ∉ Iio ‖z‖ from fun hh => h (lt_trans hh hz))]
        simp [circleAverage]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
        setIntegral_congr_set Ioo_ae_eq_Ioc, integral_smul_const,
        ← intervalIntegral.integral_of_le (norm_nonneg z), integral_id]
      by_cases h : z = 0
      · simp [h]
      simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, Complex.real_smul]
      push_cast
      rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
      field_simp


private theorem productIntegrable (M : ℝ) (w : ℝ → ℂ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 (2 * π)))
    (hb : MapsTo w (Icc 0 (2 * π)) (ball 0 M)) :
    Integrable (Function.uncurry (fun t a => (w t - a)⁻¹ * deriv w t))
      ((volume.restrict (Ioc 0 (2 * π))).prod (volume.restrict (ball (0 : ℂ) M))) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hd : IntegrableOn (deriv w) (Ioo 0 (2 * π)) := by
    have h := hw.continuousOn_derivWithin (uniqueDiffOn_Icc two_pi_pos) le_rfl
    apply ((h.integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hw' := (hw.continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable
    (μ := volume) measurableSet_Ioo
  have hm : AEStronglyMeasurable (Function.uncurry (fun t a => (w t - a)⁻¹ * deriv w t))
      ((volume.restrict (Ioo 0 (2 * π))).prod (volume.restrict (ball (0 : ℂ) M))) := by
    exact ((hw'.aemeasurable.comp_fst.sub measurable_snd.aemeasurable).inv.mul
      hd.aestronglyMeasurable.aemeasurable.comp_fst).aestronglyMeasurable
  have hball : ∀ t ∈ Ioo 0 (2 * π), ‖w t‖ < M := by
    intro t ht
    simpa only [mem_ball, dist_zero_right] using hb (Ioo_subset_Icc_self ht)
  rw [integrable_prod_iff hm]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (diskKernelBound M (w t) (hball t ht)).1.mul_const (deriv w t)
  · apply (hd.norm.const_mul (2 * π * (2 * M))).mono' hm.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [Function.uncurry_apply_pair, norm_mul, norm_inv, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (diskKernelBound M _ (hball t ht)).2 (norm_nonneg _)

theorem signedArea : Expected.signedArea := by
  intro M w hw _ hb
  have hi := productIntegrable M w hw hb
  simp only [intervalIntegral.integral_of_le two_pi_pos.le]
  constructor
  · exact hi.integral_prod_right.const_mul _
  · rw [integral_const_mul, ← integral_integral_swap hi]
    have he : (∫ t in Ioc 0 (2 * π), ∫ a in ball (0 : ℂ) M, (w t - a)⁻¹ * deriv w t) =
        ∫ t in Ioc 0 (2 * π), (π : ℂ) * (conj (w t) * deriv w t) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have hz : ‖w t‖ < M := by
        simpa only [mem_ball, dist_zero_right] using hb (Ioc_subset_Icc_self ht)
      dsimp only
      rw [integral_mul_const, diskKernelIntegral M _ hz, mul_assoc]
    rw [he, integral_const_mul]
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    field_simp

end FourVolumeAnalysis.AN04.SignedArea
