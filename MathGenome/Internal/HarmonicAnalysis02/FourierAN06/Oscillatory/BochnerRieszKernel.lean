import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.BochnerRieszKernel
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.PowerEndpointAsymptotic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos

open Set MeasureTheory Complex WithLp Filter
open scoped FourierTransform ContDiff ComplexConjugate Topology

namespace FourierAN06.Oscillatory

open BochnerRieszSpec (Space firstAxis)

noncomputable def bochnerRieszMultiplier {n : ℕ} (δ : ℝ) (ξ : Space n) : ℂ :=
  BochnerRieszSpec.multiplier δ ξ

noncomputable def bochnerRieszKernel {n : ℕ} (δ : ℝ) (x : Space n) : ℂ :=
  BochnerRieszSpec.kernel δ x

private noncomputable def ballWeight (δ s : ℝ) : ℝ :=
  if s < 1 then (1 - s) ^ δ else 0

private theorem ballWeight_nonneg (δ s : ℝ) : 0 ≤ ballWeight δ s := by
  unfold ballWeight
  split_ifs with h
  · exact Real.rpow_nonneg (by linarith) _
  · rfl

private theorem ballWeight_le_one {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) :
    ballWeight δ s ≤ 1 := by
  unfold ballWeight
  split_ifs with h
  · exact Real.rpow_le_one (by linarith) (by linarith) hδ
  · norm_num

private theorem measurable_ballWeight (δ : ℝ) : Measurable (ballWeight δ) := by
  unfold ballWeight
  exact (by fun_prop : Measurable (fun s : ℝ => (1 - s) ^ δ)).ite measurableSet_Iio measurable_const

private theorem multiplier_eq {n : ℕ} (δ : ℝ) (ξ : Space n) :
    BochnerRieszSpec.multiplier δ ξ = (ballWeight δ (‖ξ‖ ^ (2 : ℕ)) : ℂ) := by
  have h : ‖ξ‖ < 1 ↔ ‖ξ‖ ^ (2 : ℕ) < 1 := by
    constructor
    · intro h
      nlinarith [norm_nonneg ξ]
    · intro h
      nlinarith [norm_nonneg ξ]
  unfold BochnerRieszSpec.multiplier ballWeight
  by_cases hξ : ‖ξ‖ < 1
  · rw [ite_eq_left hξ, ite_eq_left (h.mp hξ)]
  · rw [ite_eq_right hξ, ite_eq_right (hξ ∘ h.mpr), ofReal_zero]

private theorem integrable_ballWeight (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Integrable (fun y : Space n => ballWeight δ (‖y‖ ^ (2 : ℕ))) := by
  let f (y : Space n) := ballWeight δ (‖y‖ ^ (2 : ℕ))
  have hf : Measurable f := (measurable_ballWeight δ).comp (by fun_prop)
  let s := Metric.ball (0 : Space n) 1
  have he : s.indicator f = f := by
    funext y
    by_cases hy : y ∈ s
    · exact indicator_of_mem hy _
    · have hy' : 1 ≤ ‖y‖ := by simpa [s, Metric.mem_ball, dist_zero_right] using hy
      rw [indicator_of_notMem hy, show f y = 0 by
        exact ite_eq_right (by nlinarith [sq_nonneg (‖y‖ - 1)])]
  change Integrable f
  rw [← he]
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  refine Measure.integrableOn_of_bounded (μ := volume) (M := 1)
    (s := s) (measure_ball_lt_top.ne) hf.aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (ballWeight_nonneg _ _)]
  exact ballWeight_le_one hδ (sq_nonneg _)

private theorem integrable_multiplier (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Integrable (BochnerRieszSpec.multiplier (n := n) δ) := by
  have h : BochnerRieszSpec.multiplier (n := n) δ =
      fun x => (ballWeight δ (‖x‖ ^ (2 : ℕ)) : ℂ) := funext (multiplier_eq δ)
  rw [h]
  exact (integrable_ballWeight n hδ).ofReal (𝕜 := ℂ)

private theorem radial_kernel (n : ℕ) (δ : ℝ) :
    (BochnerRieszSpec.kernel (n := n) δ).IsRadial := by
  rw [Function.isRadial_iff_comp_linearIsometryEquiv]
  intro A
  have hmult : BochnerRieszSpec.multiplier δ ∘ A = BochnerRieszSpec.multiplier δ := by
    funext x
    simp [BochnerRieszSpec.multiplier, A.norm_map]
  funext x
  change 𝓕⁻ (BochnerRieszSpec.multiplier δ) (A x) = _
  rw [← Real.fourierInv_comp_linearIsometry, hmult]
  rfl

private theorem bounded_kernel (n : ℕ) (δ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Space n, ‖BochnerRieszSpec.kernel δ x‖ ≤ B := by
  refine ⟨∫ x : Space n, ‖BochnerRieszSpec.multiplier δ x‖,
    integral_nonneg (fun _ => norm_nonneg _), fun x => ?_⟩
  rw [BochnerRieszSpec.kernel, Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

private noncomputable def sliceMass (k : ℕ) (δ : ℝ) : ℝ :=
  ∫ y : Space k, ballWeight δ (‖y‖ ^ (2 : ℕ))

private theorem sliceMass_pos (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 < sliceMass k δ := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => ballWeight_nonneg _ _)
    (integrable_ballWeight k hδ)).2
  have hs : Metric.ball (0 : Space k) 1 ⊆
      Function.support (fun y : Space k => ballWeight δ (‖y‖ ^ (2 : ℕ))) := by
    intro y hy
    have hy' : ‖y‖ < 1 := by simpa [Metric.mem_ball] using hy
    have hs' : ‖y‖ ^ (2 : ℕ) < 1 := by nlinarith [norm_nonneg y]
    exact (show 0 < ballWeight δ (‖y‖ ^ (2 : ℕ)) by
      rw [ballWeight, ite_eq_left hs']
      exact Real.rpow_pos_of_pos (by linarith) _).ne'
  exact (Metric.measure_ball_pos volume (0 : Space k) zero_lt_one).trans_le (measure_mono hs)

private theorem slice_integral (k : ℕ) (δ t : ℝ) :
    (∫ y : Space k, ballWeight δ (t ^ (2 : ℕ) + ‖y‖ ^ (2 : ℕ))) =
      if t ∈ Ioo (-1 : ℝ) 1 then sliceMass k δ * (1 - t ^ (2 : ℕ)) ^ (δ + (k : ℝ) / 2)
      else 0 := by
  classical
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  · rw [ite_eq_left ht]
    have ha : 0 < 1 - t ^ (2 : ℕ) := by
      obtain ⟨h₁, h₂⟩ := ht
      nlinarith [mul_pos (show 0 < 1 + t by linarith) (show 0 < 1 - t by linarith)]
    let ρ := Real.sqrt (1 - t ^ (2 : ℕ))
    have hρ : 0 < ρ := Real.sqrt_pos.2 ha
    have hρsq : ρ ^ (2 : ℕ) = 1 - t ^ (2 : ℕ) := Real.sq_sqrt ha.le
    let f (y : Space k) := ballWeight δ (t ^ (2 : ℕ) + ‖y‖ ^ (2 : ℕ))
    have he (y : Space k) : f (ρ • y) = (1 - t ^ (2 : ℕ)) ^ δ * ballWeight δ (‖y‖ ^ (2 : ℕ)) := by
      have hnorm : ‖ρ • y‖ ^ (2 : ℕ) = (1 - t ^ (2 : ℕ)) * ‖y‖ ^ (2 : ℕ) := by
        rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_pow, hρsq]
      have heq : 1 - (t ^ (2 : ℕ) + ‖ρ • y‖ ^ (2 : ℕ)) =
          (1 - t ^ (2 : ℕ)) * (1 - ‖y‖ ^ (2 : ℕ)) := by rw [hnorm]; ring
      have hiff : t ^ (2 : ℕ) + ‖ρ • y‖ ^ (2 : ℕ) < 1 ↔ ‖y‖ ^ (2 : ℕ) < 1 := by
        rw [← sub_pos, heq, mul_pos_iff_of_pos_left ha, sub_pos]
      simp only [f, ballWeight, hiff]
      split_ifs with hy
      · rw [heq, Real.mul_rpow ha.le (by linarith)]
      · rw [mul_zero]
    have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space k)) f ρ
      (hR := hρ.le)
    simp_rw [he] at hscale
    rw [integral_const_mul, smul_eq_mul, finrank_euclideanSpace_fin] at hscale
    have hρp : ρ ^ k = (1 - t ^ (2 : ℕ)) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_natCast, show ρ = (1 - t ^ (2 : ℕ)) ^ (1 / 2 : ℝ) by
        exact Real.sqrt_eq_rpow _, ← Real.rpow_mul ha.le]
      congr 1
      ring
    change ∫ y, f y = _
    rw [← div_eq_inv_mul, eq_div_iff (pow_ne_zero _ hρ.ne')] at hscale
    rw [← hscale, hρp, Real.rpow_add ha]
    unfold sliceMass
    ring
  · rw [ite_eq_right ht]
    have ht' : 1 ≤ t ^ (2 : ℕ) := by
      simp only [mem_Ioo, not_and_or, not_lt] at ht
      rcases ht with ht | ht <;> nlinarith
    exact integral_eq_zero_of_ae (.of_forall fun y =>
      ite_eq_right (by linarith [sq_nonneg ‖y‖]))

private noncomputable def headTail (k : ℕ) : Space (k + 1) ≃ᵐ ℝ × Space k :=
  (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin k → ℝ))))

private theorem headTail_preserving (k : ℕ) :
    MeasurePreserving (headTail k) volume (volume.prod volume) := by
  exact (PiLp.volume_preserving_ofLp (Fin (k + 1))).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin k))))

private theorem norm_sq_headTail {k : ℕ} (x : Space (k + 1)) :
    ‖x‖ ^ (2 : ℕ) = (headTail k x).1 ^ (2 : ℕ) + ‖(headTail k x).2‖ ^ (2 : ℕ) := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rfl

private noncomputable def oscillation (R t : ℝ) : ℂ := exp ((↑(R * t) : ℂ) * I)

private theorem norm_oscillation (R t : ℝ) : ‖oscillation R t‖ = 1 := by
  simp [oscillation, norm_exp, mul_re]

private noncomputable def sliceTransform (β R : ℝ) : ℂ :=
  ∫ t in (-1 : ℝ)..1, oscillation R t * (((1 - t ^ (2 : ℕ)) ^ β : ℝ) : ℂ)

private theorem kernel_axis_eq_slice (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ) :
    BochnerRieszSpec.kernel δ (r • firstAxis (Nat.succ_pos k)) =
      (sliceMass k δ : ℂ) * sliceTransform (δ + (k : ℝ) / 2) (2 * Real.pi * r) := by
  let R := 2 * Real.pi * r
  let F (p : ℝ × Space k) :=
    oscillation R p.1 * (ballWeight δ (p.1 ^ (2 : ℕ) + ‖p.2‖ ^ (2 : ℕ)) : ℂ)
  have hF (x : Space (k + 1)) :
      F (headTail k x) = oscillation R (x 0) * BochnerRieszSpec.multiplier δ x := by
    simp only [F, multiplier_eq, norm_sq_headTail x]
    rfl
  have hFi : Integrable F (volume.prod volume) := by
    apply ((headTail_preserving k).integrable_comp_emb (headTail k).measurableEmbedding).mp
    refine (integrable_multiplier (k + 1) hδ).norm.mono' ?_ (.of_forall fun x => ?_)
    · have hmeas : Measurable F := by
        apply Measurable.mul
        · dsimp [oscillation]; fun_prop
        · exact Complex.continuous_ofReal.measurable.comp ((measurable_ballWeight δ).comp (by fun_prop))
      exact (hmeas.comp (headTail k).measurable).aestronglyMeasurable
    · simp [Function.comp_apply, hF, norm_oscillation]
  have hinner (x : Space (k + 1)) :
      inner ℝ x (r • firstAxis (Nat.succ_pos k)) = r * x 0 := by
    rw [real_inner_smul_right, firstAxis, EuclideanSpace.inner_single_right]
    simp
  calc
    _ = ∫ x : Space (k + 1), F (headTail k x) := by
      rw [BochnerRieszSpec.kernel, Real.fourierInv_eq']
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      dsimp only
      rw [hF, hinner, smul_eq_mul, oscillation, show 2 * Real.pi * (r * x 0) = R * x 0 by
        dsimp [R]; ring]
    _ = ∫ p, F p ∂(volume.prod volume) :=
      (headTail_preserving k).integral_comp (headTail k).measurableEmbedding F
    _ = ∫ t : ℝ, ∫ y : Space k, F (t, y) := integral_prod F hFi
    _ = _ := by
      simp only [F, integral_const_mul, integral_complex_ofReal, slice_integral]
      rw [sliceTransform, intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      refine .of_forall fun t => ?_
      dsimp only
      by_cases ht : t ∈ Ioo (-1 : ℝ) 1
      · rw [ite_eq_left ht, indicator_of_mem ht, ofReal_mul]
        ring
      · rw [ite_eq_right ht, indicator_of_notMem ht, ofReal_zero, mul_zero]

/-- The cutoff and its reflection form a partition of unity. -/
private noncomputable def endpointCutoff (t : ℝ) : ℝ :=
  (1 + Real.smoothTransition (2 * t) - Real.smoothTransition (2 * -t)) / 2

private theorem endpointCutoff_add (t : ℝ) :
    endpointCutoff t + endpointCutoff (-t) = 1 := by
  unfold endpointCutoff
  rw [neg_neg]
  ring

private theorem endpointCutoff_eq_zero {t : ℝ} (ht : t ≤ -(1 / 2 : ℝ)) :
    endpointCutoff t = 0 := by
  rw [endpointCutoff, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

private theorem endpointCutoff_one : endpointCutoff 1 = 1 := by
  rw [endpointCutoff, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num)]
  norm_num

private theorem contDiff_endpointCutoff : ContDiff ℝ ∞ endpointCutoff := by
  have h₁ : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (2 * t)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have h₂ : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (2 * -t)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id.neg)
  exact ((contDiff_const.add h₁).sub h₂).div_const _

private noncomputable def endpointAmplitude (β u : ℝ) : ℂ :=
  (((2 - u) ^ β * endpointCutoff (1 - u) : ℝ) : ℂ)

private theorem endpointAmplitude_eq_zero (β : ℝ) {u : ℝ} (hu : 3 / 2 < u) :
    endpointAmplitude β u = 0 := by
  rw [endpointAmplitude, endpointCutoff_eq_zero (by linarith), mul_zero, ofReal_zero]

private theorem endpointAmplitude_zero (β : ℝ) : endpointAmplitude β 0 = ((2 ^ β : ℝ) : ℂ) := by
  simp [endpointAmplitude, endpointCutoff_one]

private theorem isEndpointAmplitude_endpointAmplitude (β : ℝ) :
    IsEndpointAmplitude (endpointAmplitude β) := by
  refine ⟨contDiff_iff_contDiffAt.mpr (fun u => ?_) |>.contDiffOn,
    3 / 2, fun _ hu => endpointAmplitude_eq_zero β hu⟩
  by_cases hu : u < 2
  · have hp : ContDiffAt ℝ ∞ (fun v : ℝ => (2 - v) ^ β) u :=
      (contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (sub_ne_zero.mpr hu.ne')
    have hc : ContDiff ℝ ∞ (fun v : ℝ => endpointCutoff (1 - v)) :=
      contDiff_endpointCutoff.comp (contDiff_const.sub contDiff_id)
    exact ofRealCLM.contDiff.contDiffAt.comp u (hp.mul hc.contDiffAt)
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (3 / 2 : ℝ) < u by linarith)] with v hv
    exact endpointAmplitude_eq_zero β hv

private theorem conj_oscillation_neg (R t : ℝ) :
    conj (oscillation R (-t)) = oscillation R t := by
  rw [oscillation, oscillation, ← exp_conj]
  simp

private theorem sliceTransform_eq_endpoint {β : ℝ} (hβ : 0 ≤ β) (R : ℝ) :
    sliceTransform β R =
      ((2 * (oscillation R 1 * powerEndpointIntegral β (endpointAmplitude β) R).re : ℝ) : ℂ) := by
  let f (t : ℝ) := oscillation R t * (((1 - t ^ (2 : ℕ)) ^ β * endpointCutoff t : ℝ) : ℂ)
  have hf : Continuous f := by
    have hw : Continuous (fun t : ℝ => (1 - t ^ (2 : ℕ)) ^ β) :=
      (Real.continuous_rpow_const hβ).comp (continuous_const.sub (continuous_id.pow 2))
    exact (by unfold oscillation; fun_prop : Continuous (oscillation R)).mul
      (Complex.continuous_ofReal.comp (hw.mul contDiff_endpointCutoff.continuous))
  have hconj : Continuous (fun t => conj (f (-t))) :=
    Complex.continuous_conj.comp (hf.comp continuous_neg)
  have hsplit (t : ℝ) :
      oscillation R t * (((1 - t ^ (2 : ℕ)) ^ β : ℝ) : ℂ) = f t + conj (f (-t)) := by
    simp only [f, map_mul, conj_oscillation_neg, conj_ofReal, neg_sq, ofReal_mul]
    rw [← mul_add, ← mul_add, ← ofReal_add, endpointCutoff_add, ofReal_one,
      mul_one]
  have hendpoint :
      (∫ t in (-1 : ℝ)..1, f t) = oscillation R 1 * powerEndpointIntegral β (endpointAmplitude β) R := by
    have hchange := intervalIntegral.integral_comp_sub_left f (a := (0 : ℝ)) (b := 2) 1
    rw [show (1 : ℝ) - 2 = -1 by norm_num, sub_zero] at hchange
    rw [← hchange, intervalIntegral.integral_of_le (by norm_num), powerEndpointIntegral,
      ← integral_const_mul]
    let g (u : ℝ) := oscillation R 1 *
      (exp (-(R : ℂ) * I * (u : ℂ)) * (↑(u ^ β) : ℂ) * endpointAmplitude β u)
    change (∫ u in Ioc (0 : ℝ) 2, f (1 - u)) = ∫ u in Ioi (0 : ℝ), g u
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := g)
      measurableSet_Ioi (show Ioc (0 : ℝ) 2 ⊆ Ioi 0 from fun _ hu => hu.1) (by
        intro u hu
        have h₂ : 2 < u := lt_of_not_ge (fun hh => hu.2 ⟨hu.1, hh⟩)
        simp [g, endpointAmplitude_eq_zero β (show 3 / 2 < u by linarith)])]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hpow : (1 - (1 - u) ^ (2 : ℕ)) ^ β = u ^ β * (2 - u) ^ β := by
      rw [show 1 - (1 - u) ^ (2 : ℕ) = u * (2 - u) by ring, Real.mul_rpow hu.1.le (sub_nonneg.mpr hu.2)]
    have hphase : oscillation R (1 - u) = oscillation R 1 * exp (-(R : ℂ) * I * (u : ℂ)) := by
      rw [oscillation, oscillation, ← exp_add]
      congr 1
      push_cast
      ring
    simp only [f, g, endpointAmplitude, hpow, hphase, ofReal_mul]
    ring
  have hsymm : (∫ t in (-1 : ℝ)..1, f (-t)) = ∫ t in (-1 : ℝ)..1, f t := by
    simp [intervalIntegral.integral_comp_neg]
  rw [sliceTransform, intervalIntegral.integral_congr (fun t _ => hsplit t),
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hconj.intervalIntegrable _ _),
    intervalIntegral.intervalIntegral_conj, hsymm, hendpoint, Complex.add_conj]

private theorem sliceTransform_decay {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      ‖sliceTransform β R‖ ≤ C * (1 + R) ^ (-β - 1) := by
  obtain ⟨C, hC, hbound⟩ :=
    powerEndpoint_decay β (endpointAmplitude β) hβ (isEndpointAmplitude_endpointAmplitude β)
  refine ⟨2 * C, by positivity, fun R hR => ?_⟩
  rw [sliceTransform_eq_endpoint hβ, norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_oscillation, one_mul]
  exact hbound R hR

private noncomputable def sliceCoefficient (β : ℝ) : ℝ :=
  2 * (2 ^ β * Real.Gamma (β + 1))

private theorem sliceCoefficient_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < sliceCoefficient β := by
  unfold sliceCoefficient
  have hG := Real.Gamma_pos_of_pos (show 0 < β + 1 by linarith)
  positivity

private theorem sliceTransform_asymptotic {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ‖sliceTransform β R -
        ((sliceCoefficient β * R ^ (-β - 1) * Real.cos (R - Real.pi * (β + 1) / 2) : ℝ) : ℂ)‖
        ≤ C * R ^ (-β - 2) := by
  obtain ⟨C, hC, hbound⟩ :=
    powerEndpoint_asymptotic β (endpointAmplitude β) hβ (isEndpointAmplitude_endpointAmplitude β)
  refine ⟨2 * C, by positivity, fun R hR => ?_⟩
  let θ : ℝ := Real.pi * (β + 1) / 2
  let a : ℝ := 2 ^ β * Real.Gamma (β + 1)
  let L : ℂ := (a : ℂ) * exp (-(θ : ℂ) * I) * ((R ^ (-β - 1) : ℝ) : ℂ)
  let J := powerEndpointIntegral β (endpointAmplitude β) R
  have hj : ‖J - L‖ ≤ C * R ^ (-β - 2) := by
    simpa only [J, L, a, θ, endpointAmplitude_zero, ofReal_mul] using hbound R hR
  have hreal : (oscillation R 1 * L).re = a * R ^ (-β - 1) * Real.cos (R - θ) := by
    have he : oscillation R 1 * L =
        ((a * R ^ (-β - 1) : ℝ) : ℂ) * exp ((↑(R - θ) : ℂ) * I) := by
      have hphase : (↑(R - θ) : ℂ) * I = (R : ℂ) * I + -(θ : ℂ) * I := by
        push_cast
        ring
      dsimp only [L]
      have hcast : (↑(a * R ^ (-β - 1)) : ℂ) = (a : ℂ) * ↑(R ^ (-β - 1)) :=
        ofReal_mul _ _
      rw [oscillation, mul_one, hphase, exp_add, hcast]
      ring
    rw [he, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re]
  have hd := Complex.abs_re_le_norm (oscillation R 1 * (J - L))
  rw [norm_mul, norm_oscillation, one_mul, mul_sub, sub_re, hreal] at hd
  rw [sliceTransform_eq_endpoint hβ, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  change |2 * (oscillation R 1 * J).re - 2 * a * R ^ (-β - 1) * Real.cos (R - θ)| ≤ _
  rw [show 2 * (oscillation R 1 * J).re - 2 * a * R ^ (-β - 1) * Real.cos (R - θ) =
    2 * ((oscillation R 1 * J).re - a * R ^ (-β - 1) * Real.cos (R - θ)) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hd.trans hj) (by norm_num : (0 : ℝ) ≤ 2)

private theorem firstAxis_norm {n : ℕ} (hn : 0 < n) : ‖firstAxis hn‖ = 1 := by
  rw [firstAxis, PiLp.norm_single, norm_one]

theorem bochnerRieszKernel_sizeAndOscillation : BochnerRieszSpec.sizeAndOscillation := by
  intro n hn δ hδ
  cases n with
  | zero => omega
  | succ k =>
    dsimp only
    have hdim : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    rw [hdim]
    let β : ℝ := δ + (k : ℝ) / 2
    let A := sliceMass k δ
    let w : ℝ := 2 * Real.pi
    have hw : 1 ≤ w := by dsimp [w]; linarith [Real.pi_gt_three]
    have hwpos : 0 < w := zero_lt_one.trans_le hw
    have hβ : 0 ≤ β := by dsimp [β]; positivity
    have hA : 0 < A := sliceMass_pos k hδ
    have hrad := radial_kernel (k + 1) δ
    refine ⟨hrad, bounded_kernel (k + 1) δ, ?_, ?_⟩
    · obtain ⟨C, hC, herror⟩ := sliceTransform_asymptotic hβ
      let c := A * sliceCoefficient β * w ^ (-β - 1)
      refine ⟨c, mul_pos (mul_pos hA (sliceCoefficient_pos hβ)) (Real.rpow_pos_of_pos hwpos _),
        A * C * w ^ (-β - 2), by positivity, 1, le_rfl, fun r hr => ?_⟩
      have hr0 := zero_le_one.trans hr
      have hwr := one_le_mul_of_one_le_of_one_le hw hr
      let θ : ℝ := Real.pi * (β + 1) / 2
      have hterm :
          c * r ^ (-β - 1) * Real.cos (w * r - θ) =
            A * (sliceCoefficient β * (w * r) ^ (-β - 1) * Real.cos (w * r - θ)) := by
        rw [Real.mul_rpow hwpos.le hr0]
        dsimp [c]
        ring
      change ‖BochnerRieszSpec.kernel δ (r • firstAxis (Nat.succ_pos k)) -
        ((c * r ^ (-β - 1) * Real.cos (w * r - θ) : ℝ) : ℂ)‖ ≤ _
      rw [kernel_axis_eq_slice k hδ, hterm, ofReal_mul, ← mul_sub, norm_mul, norm_real,
        Real.norm_of_nonneg hA.le]
      calc
        _ ≤ A * (C * (w * r) ^ (-β - 2)) :=
          mul_le_mul_of_nonneg_left (herror (w * r) hwr) hA.le
        _ = _ := by rw [Real.mul_rpow hwpos.le hr0]; ring
    · obtain ⟨C, hC, hdecay⟩ := sliceTransform_decay hβ
      refine ⟨A * C, by positivity, fun x => ?_⟩
      let r := ‖x‖
      have hr : 0 ≤ r := norm_nonneg x
      have hx : ‖r • firstAxis (Nat.succ_pos k)‖ = ‖x‖ := by
        rw [norm_smul, firstAxis_norm, mul_one, Real.norm_of_nonneg hr]
      have he := hrad hx
      change ‖BochnerRieszSpec.kernel δ x‖ ≤ A * C * (1 + r) ^ (-β - 1)
      rw [← he, kernel_axis_eq_slice k hδ, norm_mul, norm_real, Real.norm_of_nonneg hA.le]
      calc
        _ ≤ A * (C * (1 + w * r) ^ (-β - 1)) :=
          mul_le_mul_of_nonneg_left (hdecay (w * r) (mul_nonneg hwpos.le hr)) hA.le
        _ ≤ _ := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ?_ ?_ ?_) (mul_nonneg hA.le hC)
          · linarith
          · exact add_le_add le_rfl (le_mul_of_one_le_left hr hw)
          · linarith

end FourierAN06.Oscillatory
