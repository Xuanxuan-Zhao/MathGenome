import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.TricomiIntegral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_GAMMA
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_REFLECTION
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set Filter Complex Metric
open scoped Topology
namespace JointExpansions.AN14
noncomputable section

private def K (a c z : ℂ) (t u : ℝ) :=
  exp (-z * t) * (t : ℂ) ^ (a - 1) * ((1+u : ℝ) : ℂ) ^ c

-- The two powers control the regions below and above 1, respectively.
private def G (d D B r t : ℝ) :=
  (t ^ (d-1) * Real.exp (-r*t) + t ^ (D-1+B) * Real.exp (-r*t)) * (2:ℝ)^B

private lemma G_int {d D B r : ℝ} (hd : 0 < d) (hD : 0 < D) (hB : 0 ≤ B)
    (hr : 0 < r) : IntegrableOn (G d D B r) (Ioi 0) := by
  have h (s : ℝ) (hs : -1 < s) :
      IntegrableOn (fun t : ℝ => t^s * Real.exp (-r*t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one hr
  exact ((h (d-1) (by linarith)).add (h (D-1+B) (by linarith))).mul_const _

private lemma K_le {a c z : ℂ} {d D B r t u : ℝ} (hl : d ≤ a.re) (hh : a.re ≤ D)
    (hc : c.re ≤ B) (hB : 0 ≤ B) (hz : r ≤ z.re) (ht : 0 < t)
    (hu : 0 ≤ u) (hut : u ≤ t) : ‖K a c z t u‖ ≤ G d D B r t := by
  rw [K, norm_mul, norm_mul, norm_exp, mul_re, neg_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
    norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < 1+u)]
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz) ht.le)
  have hp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+u) hc
  unfold G
  rcases le_total t 1 with h|h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity)) (by positivity))
    rw [mul_comm (Real.exp _)]
    exact mul_le_mul (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ht h
      (sub_le_sub hl le_rfl)) he (by positivity) (by positivity))
      (hp.trans (Real.rpow_le_rpow (by linarith) (by linarith) hB)) (by positivity) (by positivity)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (by positivity)) (by positivity))
    have h' := hp.trans (Real.rpow_le_rpow (by linarith) (by linarith : 1+u ≤ 2*t) hB)
    rw [Real.rpow_add ht, show t^(D-1) * t^B * Real.exp (-r*t) * 2^B =
      Real.exp (-r*t) * t^(D-1) * (2*t)^B by rw [Real.mul_rpow (by norm_num) ht.le]; ring]
    exact mul_le_mul (mul_le_mul he (Real.rpow_le_rpow_of_exponent_le h
      (sub_le_sub hh le_rfl)) (by positivity) (by positivity)) h' (by positivity) (by positivity)

private def k (a c z : ℂ) (t : ℝ) := K a c z t t

private lemma ki {a z : ℂ} (c : ℂ) (ha : 0 < a.re) (hz : 0 < z.re) :
    IntegrableOn (k a c z) (Ioi 0) := by
  refine (G_int ha ha (abs_nonneg c.re) hz).mono' ?_ ?_
  · unfold k K
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact K_le le_rfl le_rfl (le_abs_self _) (abs_nonneg _) le_rfl ht (le_of_lt ht) le_rfl

theorem tricomi_integrable :
  ∀ a b z : ℂ, 0 < a.re → 0 < z.re → IntegrableOn (tricomiKernel a b z) (Ioi 0) := by
  intro a b z ha hz
  exact ki _ ha hz

private abbrev P := ℂ × ℂ × ℂ
private def F (p : P) := tricomiKernel p.1 p.2.1 p.2.2

private lemma fd (t : ℝ) (ht : 0 < t) : Differentiable ℂ (fun p => F p t) := by
  unfold F tricomiKernel
  simp only [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by linarith : (1+t : ℝ) ≠ 0))]
  fun_prop

private lemma fm (p : P) :
    AEStronglyMeasurable (fun t => fderiv ℂ (fun q => F q t) p)
      (volume.restrict (Ioi 0)) := by
  rw [← map_comap_subtype_coe measurableSet_Ioi,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).aestronglyMeasurable_map_iff]
  let f := fun t : Ioi (0:ℝ) => fun q : P => F q t
  have h : Continuous (Function.uncurry f) := by
    rw [continuous_iff_continuousAt]
    intro x
    unfold Function.uncurry f F tricomiKernel
    have ht : 0 < x.1.val := x.1.property
    refine ContinuousAt.mul (ContinuousAt.mul ?_ (ContinuousAt.cpow ?_ ?_ ?_)) (ContinuousAt.cpow ?_ ?_ ?_)
    all_goals first | exact Continuous.continuousAt (by fun_prop) | simp [Complex.mem_slitPlane_iff, ht]
    linarith
  exact ((measurable_fderiv_with_param ℂ h).comp
    (measurable_id.prodMk (measurable_const (a := p)))).aestronglyMeasurable

-- Apply the Schwarz estimate on balls of half the radius to dominate the derivative.
private lemma joint (p : P) (ha : 0 < p.1.re) (hz : 0 < p.2.2.re) :
    DifferentiableAt ℂ (fun q => ∫ t in Ioi (0:ℝ), F q t) p := by
  let B := |(p.2.1-p.1-1).re|+1
  have hB : 0 ≤ B := by unfold B; positivity
  let g := G (p.1.re/2) (p.1.re+1) B (p.2.2.re/2)
  have hg : IntegrableOn g (Ioi 0) :=
    G_int (half_pos ha) (by linarith) hB (half_pos hz)
  have hn : ∀ᶠ q : P in 𝓝 p, ∀ t : ℝ, 0 < t → ‖F q t‖ ≤ g t := by
    filter_upwards [ (show Continuous (fun q : P => q.1.re) by fun_prop).continuousAt
        (Ioo_mem_nhds (half_lt_self ha) (lt_add_one _)),
      (show Continuous (fun q : P => (q.2.1-q.1-1).re) by fun_prop).continuousAt
        (Iio_mem_nhds (show (p.2.1-p.1-1).re < B from
          lt_add_of_le_of_pos (le_abs_self _) one_pos)),
      (show Continuous (fun q : P => q.2.2.re) by fun_prop).continuousAt
        (Ioi_mem_nhds (half_lt_self hz))] with q h1 h2 h3 t ht
    exact K_le h1.1.le h1.2.le (le_of_lt h2) hB (le_of_lt h3) ht ht.le le_rfl
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp hn
  have hr := half_pos hR
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F)
    (F' := fun q t => fderiv ℂ (fun w => F w t) q) (ball_mem_nhds p hr)
    (Eventually.of_forall fun q => by unfold F tricomiKernel; fun_prop)
    (ki _ ha hz) (fm p) ?_ ((hg.add hg).div_const (R/2)) ?_).differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht q hq
    apply Complex.norm_fderiv_le_div_of_mapsTo_ball (fd t ht).differentiableOn _ hr
    intro w hw
    have hq' := mem_ball.mp hq
    rw [mem_closedBall, dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (add_le_add
      (h (mem_ball.mpr (by linarith [dist_triangle w q p, mem_ball.mp hw])) t ht)
      (h (mem_ball.mpr (by linarith)) t ht))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht q _
    exact (fd t ht q).hasFDerivAt

theorem tricomi_holomorphic :
  ∀ a b z : ℂ, 0 < a.re → 0 < z.re →
    DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => tricomiU p.1 p.2.1 p.2.2) (a,b,z) := by
  intro a b z ha hz
  exact ((Gamma_reciprocal.2.1.differentiableAt).comp (a,b,z) differentiableAt_fst).mul
    (joint (a,b,z) ha hz)


private def scaled (a c : ℂ) (x t : ℝ) := K a c 1 t (t/x)

private lemma scaled_limit (a c : ℂ) (ha : 0 < a.re) :
    Tendsto (fun x => ∫ t in Ioi (0:ℝ), scaled a c x t) atTop (𝓝 (Gamma a)) := by
  rw [Gamma_eq_integral ha, GammaIntegral]
  apply tendsto_integral_filter_of_dominated_convergence _
    _ _ (G_int ha ha (abs_nonneg c.re) zero_lt_one)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h : Tendsto (fun x : ℝ => ((1+t/x : ℝ) : ℂ)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (continuous_ofReal.tendsto (1+0)).comp
        (tendsto_const_nhds (x := (1:ℝ)) |>.add (tendsto_const_nhds (x := t) |>.div_atTop tendsto_id))
    have hh := h.cpow (tendsto_const_nhds (x := c)) one_mem_slitPlane
    simpa [scaled,K, ofReal_exp] using
      (tendsto_const_nhds (x := exp (-(t:ℂ)) * (t:ℂ)^(a-1))).mul hh
  · exact Eventually.of_forall fun x => by unfold scaled K; fun_prop
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    exact K_le le_rfl le_rfl (le_abs_self _) (abs_nonneg _) (by simp) ht'
      (div_nonneg ht'.le (by linarith)) (div_le_self ht'.le hx)

private lemma scale_eq (a c : ℂ) (x : ℝ) (hx : 0 < x) :
    (x:ℂ)^a * (∫ t in Ioi (0:ℝ), k a c x t) =
      ∫ t in Ioi (0:ℝ), scaled a c x t := by
  have h := integral_comp_mul_left_Ioi (scaled a c x) 0 hx
  rw [mul_zero, Complex.real_smul, ofReal_inv, ← div_eq_inv_mul, eq_div_iff
    (ofReal_ne_zero.mpr hx.ne')] at h
  rw [← h, ← integral_mul_const, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  unfold scaled k K
  dsimp only
  have hx0 := ofReal_ne_zero.mpr hx.ne'
  rw [mul_div_cancel_left₀ t hx.ne', ofReal_mul, mul_cpow_ofReal_nonneg hx.le (le_of_lt ht),
    cpow_sub a 1 (ofReal_ne_zero.mpr hx.ne'), cpow_one, neg_one_mul, neg_mul]
  field_simp

theorem tricomi_normalization :
  ∀ a b : ℂ, 0 < a.re →
    Tendsto (fun x : ℝ => (x : ℂ) ^ a * tricomiU a b x) atTop (𝓝 1) := by
  intro a b ha
  have h := (scaled_limit a (b-a-1) ha).const_mul (Gamma a)⁻¹
  rw [inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos ha)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [← scale_eq _ _ x hx, mul_left_comm]
  rfl

-- Keep c = b - a - 1 fixed when shifting the exponent of t.
private def J (a c z : ℂ) := ∫ t in Ioi (0:ℝ), k a c z t

private lemma shift (a c z : ℂ) {t : ℝ} (ht : 0 < t) :
    k (a+1) c z t = k a c z t * t := by
  unfold k K
  rw [add_sub_cancel_right, cpow_sub a 1 (ofReal_ne_zero.mpr ht.ne'), cpow_one]
  have h := ofReal_ne_zero.mpr ht.ne'
  field_simp

private lemma addpos {a : ℂ} (ha : 0 < a.re) : 0 < (a+1).re := by
  simp only [add_re, one_re]; positivity

private lemma jd {a z : ℂ} (c : ℂ) (ha : 0 < a.re) (hz : 0 < z.re) :
    HasDerivAt (J a c) (-J (a+1) c z) z := by
  have h := half_pos hz
  have hn : {w : ℂ | z.re/2 < w.re} ∈ 𝓝 z :=
    continuous_re.continuousAt (Ioi_mem_nhds (half_lt_self hz))
  unfold J
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := k a c)
    (F' := fun w t => -k (a+1) c w t) hn
    (.of_forall fun w => by unfold k K; fun_prop) (ki c ha hz)
    (ki c (addpos ha) hz).neg.aestronglyMeasurable ?_
    (G_int (addpos ha) (addpos ha) (abs_nonneg c.re) h) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    rw [norm_neg]
    exact K_le le_rfl le_rfl (le_abs_self _) (abs_nonneg _) (le_of_lt hw) ht
      (le_of_lt ht) le_rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
    rw [shift _ _ _ ht]
    unfold k K
    convert (((((hasDerivAt_id' w).neg.mul_const (t:ℂ)).cexp).mul_const
      ((t:ℂ)^(a-1))).mul_const (((1+t:ℝ):ℂ)^c)) using 1
    simp only [Pi.neg_apply]
    ring

private lemma powD {x : ℝ} (hx : 0 < x) (a : ℂ) :
    HasDerivAt (fun t : ℝ => (t:ℂ)^a) (a * (x:ℂ)^(a-1)) x := by
  by_cases h : a = 0
  · simp [h]; exact hasDerivAt_const _ _
  exact hasDerivAt_ofReal_cpow_const hx.ne' h

private lemma atInfinity {a z : ℂ} (c : ℂ) (hz : 0 < z.re) :
    Tendsto (k a c z) atTop (𝓝 0) := by
  have h (s : ℝ) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s z.re hz
  have hg : Tendsto (G a.re a.re |c.re| z.re) atTop (𝓝 0) := by
    unfold G; simpa only [zero_add, zero_mul] using ((h (a.re-1)).add (h (a.re-1+|c.re|))).mul_const ((2:ℝ)^|c.re|)
  apply squeeze_zero_norm' _ hg
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact K_le le_rfl le_rfl (le_abs_self _) (abs_nonneg _) le_rfl ht ht.le le_rfl

private lemma primitiveD (a c z : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (k (a+1) (c+1) z)
      (a * k a c z t + (c+a+1-z) * k (a+1) c z t -
        z * k (a+1+1) c z t) t := by
  have h1 : 0 < 1+t := by linarith
  have h := (powD h1 (c+1)).scomp t ((hasDerivAt_id' t).const_add 1)
  have e := (((hasDerivAt_id' t).ofReal_comp.const_mul (-z)).cexp)
  rw [shift (a+1) c z ht, shift a c z ht]
  unfold k K
  simp only [add_sub_cancel_right]
  convert (e.mul (powD ht a)).mul h using 1
  · rfl
  have hpow := cpow_add (a-1) 1 (ofReal_ne_zero.mpr ht.ne')
  rw [sub_add_cancel, cpow_one] at hpow
  simp only [Function.comp_apply, Pi.mul_apply, one_smul, add_sub_cancel_right, hpow]
  rw [cpow_add c 1 (ofReal_ne_zero.mpr h1.ne'), cpow_one, ofReal_add, ofReal_one]
  ring

private lemma relation {a z : ℂ} (c : ℂ) (ha : 0 < a.re) (hz : 0 < z.re) :
    a * J a c z + (c+a+1-z) * J (a+1) c z - z * J (a+1+1) c z = 0 := by
  have h0 : ContinuousWithinAt (k (a+1) (c+1) z) (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    unfold k K
    simp only [add_sub_cancel_right]
    refine ContinuousAt.mul (ContinuousAt.mul (by fun_prop) ?_) ?_
    · have hh := (Complex.continuousAt_ofReal_cpow 0 a (.inl ha)).comp (f := fun x : ℝ => (x,a))
        (show ContinuousAt (fun x : ℝ => (x,a)) 0 by fun_prop)
      exact hh
    · have hh := (Complex.continuousAt_ofReal_cpow (1+0) (c+1) (.inr (by norm_num))).comp (f := fun x : ℝ => (1+x,c+1)) (x := 0)
        (show ContinuousAt (fun x : ℝ => (1+x,c+1)) 0 by fun_prop)
      exact hh
  have h := integral_Ioi_of_hasDerivAt_of_tendsto h0
    (f' := fun t => a * k a c z t + (c+a+1-z) * k (a+1) c z t - z * k (a+1+1) c z t)
    (fun _ ht => primitiveD a c z ht)
    (((ki c ha hz).const_mul a).add ((ki c (addpos ha) hz).const_mul (c+a+1-z)) |>.sub
      ((ki c (addpos (addpos ha)) hz).const_mul z))
    (atInfinity (a := a+1) (c+1) hz)
  have hn : a ≠ 0 := by intro he; simp [he] at ha
  have hv : k (a+1) (c+1) z 0 = 0 := by simp [k,K,zero_cpow hn]
  rw [hv, sub_zero, integral_sub (f := fun t => a * k a c z t + (c+a+1-z) * k (a+1) c z t)
    (((ki c ha hz).const_mul a).add ((ki c (addpos ha) hz).const_mul (c+a+1-z)))
    ((ki c (addpos (addpos ha)) hz).const_mul z),
    integral_add ((ki c ha hz).const_mul a) ((ki c (addpos ha) hz).const_mul (c+a+1-z)),
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  exact h

theorem tricomi_equation :
  ∀ a b z : ℂ, 0 < a.re → 0 < z.re →
    z * deriv (deriv (tricomiU a b)) z + (b-z) * deriv (tricomiU a b) z -
      a * tricomiU a b z = 0 := by
  intro a b z ha hz
  let c := b-a-1
  have hd : deriv (tricomiU a b) =ᶠ[𝓝 z] fun w => (Gamma a)⁻¹ * (-J (a+1) c w) := by
    filter_upwards [continuous_re.continuousAt (Ioi_mem_nhds hz)] with w hw
    exact ((jd c ha (show 0 < w.re from hw)).const_mul (Gamma a)⁻¹).deriv
  have hdd := (((jd c (addpos ha) hz).neg.const_mul (Gamma a)⁻¹).congr_of_eventuallyEq hd).deriv
  rw [hdd, hd.eq_of_nhds]
  have h := relation c ha hz
  rw [show c+a+1-z = b-z by unfold c; ring] at h
  change _ - a * ((Gamma a)⁻¹ * J a c z) = 0
  linear_combination -(Gamma a)⁻¹ * h

end
end JointExpansions.AN14
