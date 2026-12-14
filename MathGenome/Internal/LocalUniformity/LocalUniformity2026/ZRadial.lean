import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZRadial
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend

open MeasureTheory Set
open scoped FourierTransform ContDiff RealInnerProductSpace Topology

namespace LocalUniformity.Eisenstein.Radial

noncomputable section

def profile : RadialSpec.profileType := RadialSpec.profile

private def density : ℝ := 2 / Real.sqrt 3

private theorem density_pos : 0 < density := by unfold density; positivity

private theorem phase_eq (z : ℂ) : phase z = additivePhase (density * z.im) := by
  have ho : omega.re = -(1 / 2 : ℝ) ∧ omega.im = Real.sqrt 3 / 2 := by
    unfold omega additivePhase
    rw [show 2 * Real.pi * (1 / 3) = Real.pi / 3 + Real.pi / 3 by ring]
    constructor
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_add, Real.cos_pi_div_three,
        Real.sin_pi_div_three]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_add, Real.cos_pi_div_three,
        Real.sin_pi_div_three]
      ring
  have hlr : lambda.re = 0 := by norm_num [lambda, Complex.mul_re, ho.1]
  have hli : lambda.im = Real.sqrt 3 := by simp [lambda, Complex.mul_im, ho.2]; ring
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hnorm : Complex.normSq lambda = 3 := by
    simp [Complex.normSq_apply, hlr, hli, ← sq]
  unfold phase
  congr 1
  simp only [trace, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.div_re,
    hlr, hli, hnorm, mul_zero]
  unfold density
  have hroot : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  linear_combination 2 * z.im * hsq

private def mulEquiv (a : ℂ) (ha : a ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (Units.mulLeftLinearEquiv ℝ ℂ (Units.mk0 a ha)).toContinuousLinearEquiv

private theorem mulEquiv_apply (a : ℂ) (ha : a ≠ 0) (z : ℂ) :
    mulEquiv a ha z = a * z := rfl

private def frequency : ℂ ≃L[ℝ] ℂ :=
  Complex.conjCLE.trans (mulEquiv ((density : ℂ) * Complex.I) (by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr density_pos.ne') Complex.I_ne_zero))

private theorem frequency_apply (w : ℂ) :
    frequency w = (density : ℂ) * Complex.I * (starRingEnd ℂ) w := rfl

private theorem norm_frequency (w : ℂ) : ‖frequency w‖ = density * ‖w‖ := by
  simp [frequency_apply, Complex.norm_real, abs_of_pos density_pos]

private theorem fourier_eq (f : ℂ → ℂ) (w : ℂ) :
    fourier f w = density • (𝓕 f) (frequency w) := by
  unfold fourier
  change (∫ z, f z * fourierKernel z w ∂(ENNReal.ofReal density • volume)) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal density_pos.le,
    Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [fourierKernel, phase_eq, additivePhase, smul_eq_mul, mul_comm (f z)]
  congr 3
  simp [Complex.inner, frequency_apply, Complex.mul_re, Complex.mul_im]
  ring

private def transformMap (f : SchwartzMap ℂ ℂ) : SchwartzMap ℂ ℂ :=
  density • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ frequency (𝓕 f)

private theorem transformMap_apply (f : SchwartzMap ℂ ℂ) (w : ℂ) :
    transformMap f w = fourier f w := (fourier_eq f w).symm

private theorem fourier_same_norm {f : ℂ → ℂ}
    (hf : ∀ a b, ‖a‖ = ‖b‖ → f a = f b) {x y : ℂ} (h : ‖x‖ = ‖y‖) :
    (𝓕 f) x = (𝓕 f) y := by
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (by rw [← h, hx, norm_zero])
    rw [hx, hy]
  let a := y / x
  have ha : ‖a‖ = 1 := by
    rw [norm_div, ← h, div_self (norm_ne_zero_iff.mpr hx)]
  have ha' : a ≠ 0 := by
    intro he
    simp [he] at ha
  let A : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { (mulEquiv a ha').toLinearEquiv with
      norm_map' := fun z => by change ‖mulEquiv a ha' z‖ = _; rw [mulEquiv_apply, norm_mul, ha, one_mul] }
  have hA : A x = y := by
    change mulEquiv a ha' x = _
    simp [mulEquiv_apply, a, div_mul_cancel₀ _ hx]
  have hcomp : f ∘ A = f := funext fun z => hf _ _ (A.norm_map z)
  simpa only [hcomp, hA] using Real.fourier_comp_linearIsometry A f x

private theorem transform_radial {f : ℂ → ℂ}
    (hf : ∀ a b, ‖a‖ = ‖b‖ → f a = f b) {x y : ℂ} (h : ‖x‖ = ‖y‖) :
    fourier f x = fourier f y := by
  have h' : ‖frequency x‖ = ‖frequency y‖ := by rw [norm_frequency, norm_frequency, h]
  rw [fourier_eq, fourier_eq, fourier_same_norm hf h']

private theorem radial_profile {f : ℂ → ℂ}
    (hf : ∀ a b, ‖a‖ = ‖b‖ → f a = f b) (z : ℂ) :
    f z = RadialSpec.profile f (normSquared z) := by
  apply hf
  simp [normSquared, Complex.norm_real, Real.sqrt_sq (norm_nonneg _)]


/-- A smooth average used to divide the derivative of an even function by its argument. -/
private def weightedAverage (k : ℕ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in Icc (0 : ℝ) 1, t ^ k • g (t * x)

private theorem hasDerivAt_weightedAverage {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (k : ℕ) (x : ℝ) :
    HasDerivAt (weightedAverage k g) (weightedAverage (k + 1) (deriv g) x) x := by
  have hd := (contDiff_infty_iff_deriv.mp hg).2
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(‖x‖ + 1)) (b := ‖x‖ + 1)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  have hcont (j : ℕ) {v : ℝ → ℂ} (hv : Continuous v) (y : ℝ) :
      Continuous (fun t : ℝ => t ^ j • v (t * y)) := by fun_prop
  unfold weightedAverage
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc (0 : ℝ) 1)) (bound := fun _ => C)
    (F := fun y t : ℝ => t ^ k • g (t * y))
    (F' := fun y t : ℝ => t ^ (k + 1) • deriv g (t * y))
    (Metric.ball_mem_nhds x zero_lt_one)
    (Filter.Eventually.of_forall fun y => (hcont k hg.continuous y).aestronglyMeasurable)
    (hcont k hg.continuous x |>.continuousOn.integrableOn_compact isCompact_Icc)
    ((hcont (k + 1) hd.continuous x).aestronglyMeasurable)
    ?_ (integrable_const _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht y hy
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hy' : ‖y‖ ≤ ‖x‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hh := norm_add_le (y - x) x
      rw [sub_add_cancel] at hh
      linarith
    have hty : |t * y| ≤ ‖x‖ + 1 := by
      rw [abs_mul, abs_of_nonneg ht0, ← Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans hy'
    have hb := hC (t * y) (by exact abs_le.mp hty)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht0 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht0 ht1)).trans hb
  · exact Filter.Eventually.of_forall fun t y _ => by
      have h := ((hg.differentiable (by simp) (t * y)).hasDerivAt.scomp y
        (by simpa [id] using (hasDerivAt_id y).const_mul t : HasDerivAt (fun u : ℝ => t * u) t y)).const_smul (t ^ k)
      change HasDerivAt (t ^ k • (g ∘ (t * ·))) _ y
      simpa only [smul_smul, pow_succ] using h

private theorem weightedAverage_smooth {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    ContDiff ℝ ∞ (weightedAverage k g) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing g k with
  | zero =>
    exact contDiff_zero.mpr (show Differentiable ℝ (weightedAverage k g) from
      fun x => (hasDerivAt_weightedAverage hg k x).differentiableAt).continuous
  | succ n ih =>
    have hd : deriv (weightedAverage k g) = weightedAverage (k + 1) (deriv g) :=
      funext fun x => (hasDerivAt_weightedAverage hg k x).deriv
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, hd]
    exact ⟨fun x => (hasDerivAt_weightedAverage hg k x).differentiableAt,
      by simp, ih (contDiff_infty_iff_deriv.mp hg).2 _⟩

private theorem even_sqrt_smooth {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (he : Function.Even g) : ContDiffOn ℝ ∞ (g ∘ Real.sqrt) (Ici 0) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing g with
  | zero => exact contDiffOn_zero.mpr (hg.continuous.comp Real.continuous_sqrt).continuousOn
  | succ n ih =>
    have hd := (contDiff_infty_iff_deriv.mp hg).2
    have hdd := (contDiff_infty_iff_deriv.mp hd).2
    have hodd : ∀ x : ℝ, deriv g (-x) = -deriv g x := by
      intro x
      have e : (fun y => g (-y)) = g := funext he
      have h := (hg.differentiable (by simp) (-x)).hasDerivAt.scomp x (show HasDerivAt (fun y : ℝ => -y) (-1) x by exact (hasDerivAt_id x).neg)
      rw [show g ∘ (fun y : ℝ => -y) = g from e] at h
      have hh := h.deriv
      simpa using (congrArg Neg.neg hh).symm
    have hzero : deriv g 0 = 0 := by
      have h := hodd 0
      rw [neg_zero] at h
      have h' : (2 : ℂ) * deriv g 0 = 0 := by linear_combination h
      exact (mul_eq_zero.mp h').resolve_left (by norm_num)
    let v : ℝ → ℂ := fun x => (1 / 2 : ℝ) • weightedAverage 0 (deriv (deriv g)) x
    have hv : ContDiff ℝ ∞ v := (weightedAverage_smooth hdd 0).const_smul _
    have hvx (x : ℝ) : x • weightedAverage 0 (deriv (deriv g)) x = deriv g x := by
      have hcomp (t : ℝ) : HasDerivAt (fun u : ℝ => deriv g (u * x))
          (x • deriv (deriv g) (t * x)) t := by
        simpa [Function.comp_def, mul_comm] using
          ((hd.differentiable (by simp) (t * x)).hasDerivAt.scomp t (show HasDerivAt (fun u : ℝ => u * x) x t by simpa [id] using (hasDerivAt_id t).mul_const x))
      have hcont : Continuous (fun t : ℝ => x • deriv (deriv g) (t * x)) := by
        have := hdd.continuous
        fun_prop
      have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (fun t _ => hcomp t) (hcont.intervalIntegrable 0 1)
      rw [intervalIntegral.integral_of_le zero_le_one, integral_smul,
        ← integral_Icc_eq_integral_Ioc] at hc
      simpa [weightedAverage, hzero] using hc
    have hve : Function.Even v := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      have h₁ := hvx (-x)
      rw [neg_smul, hodd, neg_inj] at h₁
      have h₂ := hvx x
      have h := smul_right_injective ℂ hx (h₁.trans h₂.symm)
      simp only [v, h]
    have hpos (x : ℝ) (hx : 0 < x) :
        HasDerivAt (g ∘ Real.sqrt) ((v ∘ Real.sqrt) x) x := by
      have hs := Real.sqrt_pos.2 hx
      have hd' := (hg.differentiable (by simp) (Real.sqrt x)).hasDerivAt.scomp x
        (show HasDerivAt Real.sqrt _ x from Real.hasDerivAt_sqrt hx.ne')
      convert hd' using 1
      change (1 / 2 : ℝ) • weightedAverage 0 (deriv (deriv g)) (Real.sqrt x) =
        _ • deriv g (Real.sqrt x)
      rw [← hvx (Real.sqrt x), smul_smul]
      congr 1
      field_simp
    have hz : HasDerivWithinAt (g ∘ Real.sqrt) ((v ∘ Real.sqrt) 0) (Ici 0) 0 := by
      refine hasDerivWithinAt_Ici_of_tendsto_deriv
        (s := Ioi 0) (fun x hx => (hpos x hx).differentiableAt.differentiableWithinAt)
        (hg.continuous.comp Real.continuous_sqrt).continuousWithinAt self_mem_nhdsWithin ?_
      apply ((hv.continuous.comp Real.continuous_sqrt).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
      exact (hpos t ht).deriv.symm
    have hall (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
        HasDerivWithinAt (g ∘ Real.sqrt) ((v ∘ Real.sqrt) x) (Ici 0) x := by
      rcases eq_or_lt_of_le (show 0 ≤ x from hx) with rfl | h
      · exact hz
      · exact (hpos x h).hasDerivWithinAt
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun x hx => (hall x hx).differentiableWithinAt, by simp, ?_⟩
    exact (ih hv hve).congr fun x hx =>
      (hall x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)

theorem transform : RadialSpec.transformStatement := by
  intro W f hf
  have hr : ∀ a b : ℂ, ‖a‖ = ‖b‖ → f a = f b := by
    intro a b h
    rw [hf, hf, normSquared, normSquared, h]
  refine ⟨transformMap f, transformMap_apply f, fun w =>
    radial_profile (fun a b h => transform_radial hr h) w, ?_⟩
  have hs : ContDiff ℝ ∞ (fun t : ℝ => transformMap f (t : ℂ)) :=
    (transformMap f).smooth ⊤ |>.comp Complex.ofRealCLM.contDiff
  have he : Function.Even (fun t : ℝ => transformMap f (t : ℂ)) := by
    intro t
    simp only [transformMap_apply, Complex.ofReal_neg]
    exact transform_radial hr (norm_neg _)
  change ContDiffOn ℝ ∞ (fun x : ℝ => fourier f (Real.sqrt x : ℂ)) (Ici 0)
  simpa only [Function.comp_def, transformMap_apply] using even_sqrt_smooth hs he


private def rawBump (z : ℂ) : ℝ :=
  Real.smoothTransition (1 - 36 * normSquared z)

private theorem rawBump_smooth : ContDiff ℝ ∞ rawBump := by
  unfold rawBump normSquared
  simp_rw [Complex.sq_norm, Complex.normSq_apply]
  have hr : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem rawBump_zero {z : ℂ} (hz : 1 / 6 ≤ ‖z‖) : rawBump z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by unfold normSquared; nlinarith [sq_nonneg (‖z‖ - 1/6)])

private theorem rawBump_compact : HasCompactSupport rawBump := by
  apply HasCompactSupport.intro (K := Metric.closedBall 0 (1 / 6)) (isCompact_closedBall _ _)
  intro z hz
  exact rawBump_zero ((not_le.mp (show ¬ ‖z‖ ≤ 1 / 6 by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz)).le)

private theorem rawBump_integrable : Integrable rawBump :=
  rawBump_smooth.continuous.integrable_of_hasCompactSupport rawBump_compact

private def bumpMass : ℝ := ∫ z, rawBump z

private theorem bumpMass_pos : 0 < bumpMass := by
  have h : rawBump 0 = 1 := by simp [rawBump, normSquared]
  exact rawBump_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    rawBump_compact (fun _ => Real.smoothTransition.nonneg _) (x := 0) (by simp [h])

private def bumpValue (z : ℂ) : ℝ := rawBump z / bumpMass

private theorem bump_integral : (∫ z, bumpValue z) = 1 := by
  rw [show (∫ z, bumpValue z) = bumpMass / bumpMass from integral_div _ _]
  exact div_self bumpMass_pos.ne'

private theorem bump_nonneg (z : ℂ) : 0 ≤ bumpValue z :=
  div_nonneg (Real.smoothTransition.nonneg _) bumpMass_pos.le

private def bumpMap : SchwartzMap ℂ ℂ :=
  HasCompactSupport.toSchwartzMap
    (rawBump_compact.comp_left (g := fun x : ℝ => ((x / bumpMass : ℝ) : ℂ)) (by simp))
    (Complex.ofRealCLM.contDiff.comp (rawBump_smooth.div_const bumpMass))

private theorem bumpMap_apply (z : ℂ) : bumpMap z = (bumpValue z : ℂ) := rfl

private theorem bump_radial (a b : ℂ) (h : ‖a‖ = ‖b‖) : bumpMap a = bumpMap b := by
  simp only [bumpMap_apply, bumpValue, rawBump, normSquared, h]

private theorem bump_zero {z : ℂ} (hz : 1 / 6 ≤ ‖z‖) : bumpMap z = 0 := by
  simp [bumpMap_apply, bumpValue, rawBump_zero hz]

private theorem bump_fourier_integrable (x : ℂ) :
    Integrable (fun z : ℂ => Complex.exp ((↑(-2 * Real.pi * ⟪z, x⟫) : ℂ) * Complex.I) *
      bumpMap z) := by
  refine (bumpMap.integrable (μ := volume)).norm.mono' (by fun_prop) ?_
  exact Filter.Eventually.of_forall fun z => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem ofReal_re_eq {z : ℂ} (h : z.im = 0) : (z.re : ℂ) = z := by
  apply Complex.ext <;> simp [h]

private theorem bump_fourier_real (x : ℂ) : ((𝓕 bumpMap) x).im = 0 := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [smul_eq_mul]
  let g := fun z : ℂ => (Complex.exp ((↑(-2 * Real.pi * ⟪z, x⟫) : ℂ) * Complex.I) *
    bumpMap z).im
  rw [show (∫ z : ℂ, Complex.exp ((↑(-2 * Real.pi * ⟪z, x⟫) : ℂ) * Complex.I) * bumpMap z).im =
    ∫ z, g z from (integral_im (bump_fourier_integrable x)).symm]
  change (∫ z, g z) = 0
  have hneg : ∀ z, g (-z) = -g z := by
    intro z
    simp only [g, inner_neg_left, mul_neg, Complex.exp_ofReal_mul_I_im, Complex.mul_im,
      bumpMap_apply, bumpValue, rawBump, normSquared, norm_neg, Complex.ofReal_im, mul_zero, zero_add,
      Complex.ofReal_re, Real.sin_neg, neg_mul]
  have h := integral_neg_eq_self (μ := (volume : Measure ℂ)) g
  simp_rw [hneg, integral_neg] at h
  linarith

private theorem bump_fourier_lower {x : ℂ} (hx : ‖x‖ ≤ 1) :
    1 / 2 ≤ ((𝓕 bumpMap) x).re := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [smul_eq_mul]
  rw [show (∫ z : ℂ, Complex.exp ((↑(-2 * Real.pi * ⟪z, x⟫) : ℂ) * Complex.I) * bumpMap z).re =
    ∫ z, (Complex.exp ((↑(-2 * Real.pi * ⟪z, x⟫) : ℂ) * Complex.I) * bumpMap z).re from
      (integral_re (bump_fourier_integrable x)).symm]
  rw [show (1 / 2 : ℝ) = (1 / 2) * (∫ z, bumpValue z) by rw [bump_integral, mul_one],
    ← integral_const_mul]
  refine integral_mono ((rawBump_integrable.div_const bumpMass).const_mul _) (bump_fourier_integrable x).re
    (fun z => ?_)
  simp only [bumpMap_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
  by_cases hz : ‖z‖ < 1 / 6
  · apply mul_le_mul_of_nonneg_right _ (bump_nonneg _)
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (-2 * Real.pi * ⟪z, x⟫)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    have hb : |⟪z, x⟫| ≤ 1 / 6 :=
      (abs_real_inner_le_norm z x).trans ((mul_le_of_le_one_right (norm_nonneg z) hx).trans hz.le)
    rw [abs_mul, abs_of_neg (by linarith [Real.pi_pos] : -2 * Real.pi < 0)]
    nlinarith [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
  · have hz' := bump_zero (not_lt.mp hz)
    rw [bumpMap_apply, Complex.ofReal_eq_zero] at hz'
    simp [hz']

private def majorantMap : SchwartzMap ℂ ℂ :=
  (4 : ℝ) • SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 bumpMap) (𝓕 bumpMap)

private theorem majorantMap_apply (z : ℂ) : majorantMap z = (4 : ℂ) * ((𝓕 bumpMap) z) ^ 2 := by
  simp [majorantMap, SchwartzMap.pairing_apply_apply, pow_two, Complex.real_smul]

private theorem majorantMap_radial (a b : ℂ) (h : ‖a‖ = ‖b‖) :
    majorantMap a = majorantMap b := by
  simp only [majorantMap_apply, SchwartzMap.fourier_coe, fourier_same_norm bump_radial h]

private theorem majorantMap_transform_zero {x : ℂ} (hx : 1 / 3 < ‖x‖) :
    (𝓕 majorantMap) x = 0 := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  let c := SchwartzMap.convolution B bumpMap bumpMap
  have hc' : 𝓕 c = SchwartzMap.pairing B (𝓕 bumpMap) (𝓕 bumpMap) :=
    SchwartzMap.fourier_convolution B bumpMap bumpMap
  have hc : c (-x) = 0 := by
    rw [SchwartzMap.convolution_apply]
    change (∫ y : ℂ, bumpMap y * bumpMap (-x - y)) = 0
    have hz (y : ℂ) : bumpMap y * bumpMap (-x - y) = 0 := by
      by_cases h : 1 / 6 ≤ ‖y‖
      · simp [bump_zero h]
      · have h' : 1 / 6 ≤ ‖-x - y‖ := by
          have := norm_add_le y (-x - y)
          rw [add_sub_cancel, norm_neg] at this
          linarith [lt_of_not_ge h]
        simp [bump_zero h']
    simp [hz]
  change (𝓕 ((4 : ℝ) • SchwartzMap.pairing B (𝓕 bumpMap) (𝓕 bumpMap))) x = 0
  rw [← hc', FourierTransform.fourier_smul]
  have hi := congrArg (fun u : SchwartzMap ℂ ℂ => u (-x))
    (show 𝓕⁻ (𝓕 c : SchwartzMap ℂ ℂ) = c from FourierTransform.fourierInv_fourier_eq c)
  change (𝓕⁻ (𝓕 c)) (-x) = c (-x) at hi
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe,
    neg_neg, ← SchwartzMap.fourier_coe, hc] at hi
  change (𝓕 (𝓕 c)) x = 0 at hi
  simp [hi]

theorem majorant : RadialSpec.majorantStatement := by
  let Φ : ℝ → ℝ := fun s => (majorantMap (Real.sqrt s : ℂ)).re
  let C : ℝ := (1 / (3 * density)) ^ 2
  have hC : 0 < C := by dsimp [C]; exact pow_pos (by positivity [density_pos]) 2
  have hreal (z : ℂ) : majorantMap z = ((majorantMap z).re : ℂ) := by
    have hr := ofReal_re_eq (bump_fourier_real z)
    rw [majorantMap_apply, ← hr]
    exact (ofReal_re_eq (by simp [← Complex.ofReal_pow])).symm
  refine ⟨Φ, majorantMap, C, hC, ?_, ?_, ?_, ?_, ?_⟩
  · have hs : ContDiff ℝ ∞ (fun t : ℝ => majorantMap (t : ℂ)) :=
      majorantMap.smooth ⊤ |>.comp Complex.ofRealCLM.contDiff
    have he : Function.Even (fun t : ℝ => majorantMap (t : ℂ)) := by
      intro t
      apply majorantMap_radial
      simp [Complex.norm_real]
    exact Complex.reCLM.contDiff.comp_contDiffOn (even_sqrt_smooth hs he)
  · intro s _
    rw [show Φ s = 4 * ((𝓕 bumpMap) (Real.sqrt s : ℂ)).re ^ 2 by
      dsimp [Φ]
      rw [majorantMap_apply, ← ofReal_re_eq (bump_fourier_real _)]
      norm_cast]
    positivity
  · intro s hs
    have hx : ‖(Real.sqrt s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      simpa using Real.sqrt_le_sqrt hs.2
    have hlo := bump_fourier_lower hx
    dsimp [Φ]
    rw [majorantMap_apply, ← ofReal_re_eq (bump_fourier_real _)]
    norm_cast
    nlinarith
  · intro z
    exact (radial_profile majorantMap_radial z).trans (hreal _)
  · intro s hs
    refine ⟨hs.1, le_of_not_gt (fun h => ?_)⟩
    have hz : ∀ t ∈ Ioi C, RadialSpec.profile (fourier majorantMap) t = 0 := by
      intro t ht
      rw [RadialSpec.profile, fourier_eq, ← SchwartzMap.fourier_coe, majorantMap_transform_zero]
      · simp
      · rw [norm_frequency, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hlt := Real.sqrt_lt_sqrt hC.le ht
        rw [show Real.sqrt C = 1 / (3 * density) by
          apply Real.sqrt_sq; positivity [density_pos]] at hlt
        have hh := mul_lt_mul_of_pos_left hlt density_pos
        rwa [show density * (1 / (3 * density)) = 1 / 3 by field_simp [density_pos.ne']] at hh
    have hsub : Function.support (RadialSpec.profile (fourier majorantMap)) ⊆ Iic C :=
      fun t ht => show t ≤ C from le_of_not_gt (fun hlt => ht (hz t hlt))
    exact (not_le_of_gt h) (closure_minimal hsub isClosed_Iic hs.2)


private def diameter (f : SchwartzMap ℂ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ Complex.ofRealCLM.hasTemperateGrowth
    (Complex.ofRealLI.isometry.antilipschitzWith) f

private theorem diameter_apply (f : SchwartzMap ℂ ℂ) (t : ℝ) : diameter f t = f (t : ℂ) := rfl

private def marginal (f : SchwartzMap ℂ ℂ) (y : ℝ) : ℂ :=
  ∫ x : ℝ, f ⟨x, y⟩

private theorem marginal_continuous (f : SchwartzMap ℂ ℂ) : Continuous (marginal f) := by
  let C := SchwartzMap.seminorm ℝ 0 0 f + 2 * SchwartzMap.seminorm ℝ 1 0 f +
    SchwartzMap.seminorm ℝ 2 0 f
  have hcont (y : ℝ) : Continuous (fun x : ℝ => f ⟨x, y⟩) := by
    have hh : Continuous (fun x : ℝ => Complex.measurableEquivRealProd.symm (x, y)) := by
      change Continuous (fun x : ℝ => Complex.equivRealProdCLM.symm (x, y))
      fun_prop
    exact f.continuous.comp hh
  refine continuous_of_dominated (F := fun y x : ℝ => f ⟨x, y⟩)
    (bound := fun x => C / (1 + ‖x‖) ^ 2)
    (fun y => (hcont y).aestronglyMeasurable) (fun y => Filter.Eventually.of_forall fun x => ?_)
    ?_ (Filter.Eventually.of_forall fun x => ?_)
  · let z : ℂ := ⟨x, y⟩
    have hz : ‖x‖ ≤ ‖z‖ := Complex.abs_re_le_norm z
    have H0 := SchwartzMap.norm_le_seminorm ℝ f z
    have H1 := SchwartzMap.norm_pow_mul_le_seminorm ℝ f 1 z
    have H2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ f 2 z
    change ‖f z‖ ≤ _
    rw [le_div_iff₀ (by positivity)]
    calc
      ‖f z‖ * (1 + ‖x‖) ^ 2 ≤ ‖f z‖ * (1 + ‖z‖) ^ 2 := by gcongr
      _ ≤ C := by dsimp [C]; simp only [pow_one] at H1; nlinarith
  · have H : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-2 : ℝ)) :=
      integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)
    simpa [div_eq_mul_inv, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖(_ : ℝ)‖),
      Real.rpow_natCast] using H.const_mul C
  · have hh : Continuous (fun y : ℝ => Complex.measurableEquivRealProd.symm (x, y)) := by
      change Continuous (fun y : ℝ => Complex.equivRealProdCLM.symm (x, y))
      fun_prop
    exact f.continuous.comp hh

private theorem integrable_coordinates (f : SchwartzMap ℂ ℂ) :
    Integrable (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) (volume.prod volume) := by
  have h := Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable f.integrable
  exact h

private theorem transform_diameter_eq (f : SchwartzMap ℂ ℂ) (t : ℝ) :
    fourier f (t : ℂ) = density • (𝓕 (marginal f)) (density * t) := by
  rw [fourier_eq, Real.fourier_eq', Real.fourier_real_eq_integral_exp_smul]
  congr 1
  let g := fun p : ℝ × ℝ =>
    Complex.exp ((↑(-2 * Real.pi * p.2 * (density * t)) : ℂ) * Complex.I) • f ⟨p.1, p.2⟩
  have hg : Integrable g (volume.prod volume) := by
    refine (integrable_coordinates f).norm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hcont : Continuous (fun p : ℝ × ℝ => f (Complex.equivRealProdCLM.symm p)) :=
        f.continuous.comp Complex.equivRealProdCLM.symm.continuous
      exact (show Continuous g from by unfold g; exact (by fun_prop : Continuous (fun p : ℝ × ℝ =>
        Complex.exp ((↑(-2 * Real.pi * p.2 * (density * t)) : ℂ) * Complex.I))).smul hcont).aestronglyMeasurable
    · change ‖Complex.exp ((↑(-2 * Real.pi * p.2 * (density * t)) : ℂ) * Complex.I) *
        f ⟨p.1, p.2⟩‖ ≤ ‖f ⟨p.1, p.2⟩‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc
    (∫ z : ℂ, Complex.exp ((↑(-2 * Real.pi * ⟪z, frequency (t : ℂ)⟫) : ℂ) *
        Complex.I) • f z) = ∫ p, g p ∂(volume.prod volume) := by
      change _ = ∫ p, g p
      rw [← Complex.volume_preserving_equiv_real_prod.integral_comp
        Complex.measurableEquivRealProd.measurableEmbedding g]
      apply integral_congr_ae
      filter_upwards with z
      have e : ⟪z, frequency (t : ℂ)⟫ = z.im * (density * t) := by
        simp [Complex.inner, frequency_apply, Complex.mul_re, Complex.mul_im]
        ring
      simp [g, e, mul_assoc]
    _ = ∫ y : ℝ, Complex.exp ((↑(-2 * Real.pi * y * (density * t)) : ℂ) * Complex.I) •
        marginal f y := by
      rw [integral_prod_symm g hg]
      simp only [g, marginal, integral_smul]

private theorem line_integral_eq (f : SchwartzMap ℂ ℂ) :
    (∫ t : ℝ, f (t : ℂ)) = ∫ t : ℝ, fourier f (t : ℂ) := by
  have hi : Integrable (marginal f) := (integrable_coordinates f).integral_prod_right
  have htd : Integrable (fun t : ℝ => fourier f (t : ℂ)) := by
    simpa only [← transformMap_apply, ← diameter_apply] using (diameter (transformMap f)).integrable
  have hig : Integrable (𝓕 (marginal f)) := by
    apply (integrable_comp_mul_left_iff _ density_pos.ne').mp
    convert htd.smul density⁻¹ using 1
    ext t
    change _ = density⁻¹ • fourier f (t : ℂ)
    rw [transform_diameter_eq, smul_smul, inv_mul_cancel₀ density_pos.ne', one_smul]
  have hinv := congrFun ((marginal_continuous f).fourierInv_fourier_eq hi hig) (0 : ℝ)
  rw [Real.fourierInv_eq'] at hinv
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at hinv
  calc
    (∫ t : ℝ, f (t : ℂ)) = marginal f 0 := rfl
    _ = ∫ t : ℝ, (𝓕 (marginal f)) t := hinv.symm
    _ = ∫ t : ℝ, fourier f (t : ℂ) := by
      simp_rw [transform_diameter_eq, integral_smul, Measure.integral_comp_mul_left,
        abs_of_pos (inv_pos.mpr density_pos), smul_smul, mul_inv_cancel₀ density_pos.ne', one_smul]

private theorem integral_even {g : ℝ → ℂ} (hi : Integrable g) (he : Function.Even g) :
    (∫ x, g x) = (∫ x in Ioi (0 : ℝ), g x) + (∫ x in Ioi (0 : ℝ), g x) := by
  have hh := integral_add_compl measurableSet_Ioi hi (s := Ioi (0 : ℝ))
  rw [compl_Ioi] at hh
  have hn := integral_comp_neg_Ioi (0 : ℝ) g
  rw [neg_zero] at hn
  rw [← hn] at hh
  simpa only [show (fun x : ℝ => g (-x)) = g from funext he] using hh.symm

theorem integral : RadialSpec.integralStatement := by
  intro W f hf
  have hr : ∀ a b : ℂ, ‖a‖ = ‖b‖ → f a = f b := by
    intro a b h
    rw [hf, hf, normSquared, normSquared, h]
  have h₁ (t : ℝ) : W (t ^ 2) = f (t : ℂ) := by
    rw [hf, normSquared, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h₂ (t : ℝ) : RadialSpec.profile (fourier f) (t ^ 2) = fourier f (t : ℂ) := by
    rw [radial_profile (fun a b h => transform_radial hr h) (t : ℂ), normSquared,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hi₁ : Integrable (fun t : ℝ => f (t : ℂ)) := (diameter f).integrable
  have hi₂ : Integrable (fun t : ℝ => fourier f (t : ℂ)) := by
    simpa only [← transformMap_apply, ← diameter_apply] using (diameter (transformMap f)).integrable
  simp_rw [h₁, h₂]
  refine ⟨hi₁.integrableOn, hi₂.integrableOn, ?_⟩
  have h := line_integral_eq f
  rw [integral_even hi₁ (fun t => by simp only [Complex.ofReal_neg]; exact hr _ _ (norm_neg _)),
    integral_even hi₂ (fun t => by simp only [Complex.ofReal_neg]; exact transform_radial hr (norm_neg _))] at h
  linear_combination h / 2

end

end LocalUniformity.Eisenstein.Radial
