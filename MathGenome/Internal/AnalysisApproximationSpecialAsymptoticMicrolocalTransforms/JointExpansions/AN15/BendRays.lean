import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BendRays
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.AiryIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology
namespace JointExpansions.AN15.Airy

private lemma phase_formula (s R x t : ℝ) (hs : s = 1 ∨ s = -1) :
    ((bendPoint s R t)^3 / 3 - x * bendPoint s R t).re =
      -(R^3 * Real.sin (3*t)) / 3 - x * (R * Real.sin t) := by
  have hc (y : ℝ) : Real.cos (s * y) = Real.cos y := by
    rcases hs with rfl | rfl <;> simp
  have h3 : 3 * (((s * (Real.pi / 2 - t) : ℝ) : ℂ) * I) =
      ((s * ((Real.pi / 2 - 3*t) + Real.pi) : ℝ) : ℂ) * I := by
    push_cast
    ring
  have ofReal_mul_re (a : ℝ) (b : ℂ) : ((a : ℂ) * b).re = a * b.re := by simp [mul_re]
  unfold bendPoint
  rw [sub_re, mul_pow, ← exp_nat_mul, show (↑(3 : ℕ) : ℂ) = 3 by norm_num, h3,
    ← ofReal_pow, show (3 : ℂ) = ↑(3 : ℝ) by norm_num, div_ofReal_re,
    ofReal_mul_re, exp_ofReal_mul_I_re, hc, Real.cos_add_pi, Real.cos_pi_div_two_sub,
    ofReal_mul_re, ofReal_mul_re, exp_ofReal_mul_I_re, hc, Real.cos_pi_div_two_sub]
  ring

theorem bend_phase (x : ℝ) : ∀ᶠ R : ℝ in atTop, ∀ s : ℝ, s = 1 ∨ s = -1 →
    ∀ t ∈ Icc 0 (Real.pi / 6),
    ((bendPoint s R t)^3 / 3 - x * bendPoint s R t).re ≤ -(R^3 / Real.pi) * t := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (|x| * Real.pi)]
    with R hR hx s hs t ht
  have hr : 0 ≤ R := by linarith
  have ht0 := ht.1
  have h1 := Real.mul_le_sin (x := 3*t) (by positivity) (by linarith [ht.2])
  have h2 : |x| ≤ R^2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by nlinarith)
  have h3 : -(x * (R * Real.sin t)) ≤ R^2 / Real.pi * (R * t) := by
    apply (neg_le_abs _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul h2 (mul_le_mul_of_nonneg_left
      (Real.abs_sin_le_abs.trans (abs_of_nonneg ht0).le) hr) (by positivity) (by positivity)
  rw [phase_formula s R x t hs]
  rw [div_eq_mul_inv] at h1 h3
  rw [div_eq_mul_inv (R^3)]
  linarith only [h3, mul_le_mul_of_nonneg_left h1 (pow_nonneg hr 3)]

private lemma exp_integral_bound (R : ℝ) (hr : 0 < R) (k : ℕ) :
    (∫ t in (0 : ℝ)..Real.pi / 6,
      R * R^k * Real.exp (-(R^3 / Real.pi) * t)) ≤ Real.pi * R^k / R^2 := by
  let C := Real.pi * R^k / R^2
  let a := -(R^3 / Real.pi)
  have hd (t : ℝ) : HasDerivAt (fun y => -C * Real.exp (a * y))
      (R * R^k * Real.exp (a * t)) t := by
    convert (((hasDerivAt_id' t).const_mul a).exp.const_mul (-C)) using 1
    dsimp [C, a]
    have := Real.pi_pos
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, Real.exp_zero, mul_one]
  change _ ≤ C
  have hC : 0 ≤ C := by unfold C; positivity
  linarith [mul_nonneg hC (Real.exp_pos (a * (Real.pi / 6))).le]

theorem bend_estimate (x : ℝ) (k : ℕ) (_hk : k ≤ 1) : ∀ᶠ R : ℝ in atTop,
    ∀ s : ℝ, s = 1 ∨ s = -1 → ‖bendArc s R x k‖ ≤ Real.pi * R^k / R^2 := by
  filter_upwards [bend_phase x, eventually_gt_atTop (0 : ℝ)] with R hp hr s hs
  apply le_trans _ (exp_integral_bound R hr k)
  apply intervalIntegral.norm_integral_le_of_norm_le (by positivity)
    _ (Continuous.intervalIntegrable (by fun_prop) _ _)
  refine Eventually.of_forall fun t ht => ?_
  have hn : ‖bendPoint s R t‖ = R := by
    unfold bendPoint
    rw [norm_mul, norm_exp]
    simp [abs_of_pos hr]
  have hsn : ‖(-↑s : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> simp
  unfold bendDensity kernel
  simp only [norm_mul, hsn, norm_I, one_mul, norm_pow, norm_neg, hn, norm_exp]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hp s hs t ⟨ht.1.le, ht.2⟩))
    (by positivity)

private lemma bend_endpoints (s : ℝ) (u : ℂ) (h : bendPair s u) (R : ℝ) :
    bendPoint s R 0 = R * (s * I) ∧ bendPoint s R (Real.pi / 6) = R * u := by
  unfold bendPoint
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · push_cast
    rw [show (1 : ℂ) * (↑Real.pi / 2 - 0) * I = ↑Real.pi / 2 * I by ring,
      exp_pi_div_two_mul_I, one_mul]
    unfold uPlus
    constructor
    · ring
    · congr 2
      ring
  · push_cast
    rw [show (-1 : ℂ) * (↑Real.pi / 2 - 0) * I = -↑Real.pi / 2 * I by ring,
      exp_neg_pi_div_two_mul_I]
    unfold uMinus
    constructor
    · ring
    · congr 2
      ring

private lemma bend_deriv (s R t : ℝ) :
    HasDerivAt (bendPoint s R) (-s * I * bendPoint s R t) t := by
  have ht : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := by
    exact (hasDerivAt_id' (t : ℂ)).comp_ofReal
  have hd := ((((ht.const_sub ((Real.pi : ℂ) / 2)).const_mul (s : ℂ)).mul_const I).cexp.const_mul
    (R : ℂ))
  unfold bendPoint
  push_cast
  convert hd using 1
  ring

theorem bend_identity (s : ℝ) (u : ℂ) (h : bendPair s u) (x : ℝ) (k : ℕ) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, rayMoment u k x r) =
      (∫ r in (0 : ℝ)..R, rayMoment (s * I) k x r) + bendArc s R x k := by
  have hf : Differentiable ℂ (fun w : ℂ => (-w)^k * kernel w x) := by
    unfold kernel
    fun_prop
  obtain ⟨F,hF⟩ := hf.isExactOn_univ
  have radial (v : ℂ) :
      (∫ r in (0 : ℝ)..R, rayMoment v k x r) = F (R * v) - F 0 := by
    have hd (r : ℝ) : HasDerivAt (fun y : ℝ => F (y * v)) (rayMoment v k x r) r := by
      have hv : HasDerivAt (fun y : ℝ => (y : ℂ) * v) v r := by
        simpa using (ofRealCLM.hasDerivAt (x := r)).mul_const v
      simpa only [smul_eq_mul, rayMoment, mul_assoc, Function.comp_def] using
        (hF (r * v) trivial).scomp r hv
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := R) (fun r _ => hd r)
      (Continuous.intervalIntegrable (by unfold rayMoment kernel; fun_prop) _ _)
  have ha (t : ℝ) : HasDerivAt (F ∘ bendPoint s R) (bendDensity s R x k t) t := by
    simpa only [smul_eq_mul, bendDensity, mul_assoc] using
      (hF (bendPoint s R t) trivial).scomp t (bend_deriv s R t)
  obtain ⟨h0,h1⟩ := bend_endpoints s u h R
  unfold bendArc
  rw [radial, radial, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ha t)
    (Continuous.intervalIntegrable (by unfold bendDensity bendPoint kernel; fun_prop) _ _),
    Function.comp_apply, Function.comp_apply, h0, h1]
  ring

theorem bend_limit (s : ℝ) (u : ℂ) (h : bendPair s u) (x : ℝ) (k : ℕ) (hk : k ≤ 1) :
    Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, rayMoment (s * I) k x r)
      atTop (𝓝 (∫ r : ℝ in Ioi 0, rayMoment u k x r)) := by
  have hs : s = 1 ∨ s = -1 := h.imp And.left And.left
  have hu : u = uPlus ∨ u = uMinus := h.imp And.right And.right
  have ha : Tendsto (fun R => bendArc s R x k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (g := fun R : ℝ => Real.pi * R⁻¹) ?_
    · filter_upwards [bend_estimate x k hk, eventually_ge_atTop (1 : ℝ)] with R he hr
      apply (he s hs).trans
      have hp : 0 < R := by linarith
      have hpow : R^k ≤ R := by simpa using pow_le_pow_right₀ hr hk
      calc
        _ ≤ Real.pi * R / R^2 := by gcongr
        _ = _ := by field_simp
    · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul Real.pi
  have ht := intervalIntegral_tendsto_integral_Ioi 0 (rayMoment_integrable u hu k x)
    (tendsto_id (α := ℝ) (x := atTop))
  rw [← sub_zero (∫ r : ℝ in Ioi 0, rayMoment u k x r)]
  exact (ht.sub ha).congr (fun R => by
    simp only [id_eq, bend_identity s u h x k R, add_sub_cancel_right])

end JointExpansions.AN15.Airy
