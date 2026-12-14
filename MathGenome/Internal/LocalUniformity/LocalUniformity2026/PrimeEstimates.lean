import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeEstimates
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.StripDeriv
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ordinary
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Perron
import Mathlib.NumberTheory.LSeries.Dirichlet
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.StripDeriv
open Set MeasureTheory intervalIntegral
open scoped BigOperators

namespace LocalUniformity.PrimeEstimates

noncomputable section

open PerronSpec (linePoint positivePower)
open private vertical horizontal rectangle rectangle_eq_zero
  rectangle_expKernel_crossing expKernel linePoint_re linePoint_im
  norm_linePoint_ge_re norm_linePoint_ge_im from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Perron

private def coefficients : ArithmeticSequence :=
  fun n => (ArithmeticFunction.vonMangoldt n : ℂ)

private theorem term_bridge (n : ℕ) (s : ℂ) :
    LSeries.term coefficients s (n + 1) =
      coefficients (n + 1) * positivePower (n + 1 : ℝ) (-s) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv]
  congr 1
  rw [← Complex.cpow_neg, positivePower, Nat.cast_succ,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0)]
  congr 2
  rw [Complex.ofReal_log hn.le]
  push_cast
  rfl

private theorem series_bridge (s : ℂ) (hs : 1 < s.re) :
    PerronSpec.dirichletSeries coefficients s = LSeries coefficients s := by
  unfold PerronSpec.dirichletSeries LSeries
  conv_lhs => enter [1, n]; rw [← term_bridge]
  have h : LSeriesSummable coefficients s := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have he := tsum_eq_zero_add' (f := LSeries.term coefficients s) (h.comp_injective Nat.succ_injective)
  rw [LSeries.term_zero, zero_add] at he
  exact he.symm

private theorem norm_power {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖positivePower x s‖ = x ^ s.re := by
  simp [positivePower, Complex.norm_exp, Complex.mul_re, Real.rpow_def_of_pos hx]

private theorem abs_convergent {c : ℝ} (hc : 1 < c) :
    PerronSpec.absolutelyConvergent coefficients c := by
  have h : LSeriesSummable coefficients (c : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa)
  have hs := h.comp_injective (show Function.Injective (fun n : ℕ => n + 1) from
    fun a b hab => Nat.add_right_cancel hab)
  unfold PerronSpec.absolutelyConvergent
  convert hs.norm using 1
  funext n
  rw [Function.comp_apply, term_bridge, norm_mul, norm_power (by positivity)]
  simp

private theorem partial_sum (x : ℝ) :
    (∑ n ∈ initialSegment ⌊x⌋₊, coefficients n) = (Chebyshev.psi x : ℂ) := by
  rw [Chebyshev.psi, Complex.ofReal_sum]
  congr 1

theorem reciprocalMertens_conditional : PrimeEstimatesSpec.reciprocalMertensStatement :=
  Ordinary.reciprocalMertens

theorem primeProduct_conditional : PrimeEstimatesSpec.primeProductStatement :=
  Ordinary.primeProduct

private def integrand (g : ℂ → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  (g s + (s - 1)⁻¹) * positivePower x s / s

private theorem rectangle_residue (g : ℂ → ℂ) {x a c T d : ℝ}
    (hx : 0 < x) (ha : 0 < a) (ha₁ : a < 1) (hc : 1 < c) (hT : 0 < T) (hd : d < a)
    (hg : ∀ s : ℂ, d < s.re → DifferentiableAt ℂ g s) :
    rectangle (integrand g x) a c T = 2 * Real.pi * x := by
  let H : ℂ → ℂ := fun s => positivePower x s / s
  let G : ℂ → ℂ := fun s => g s * H s + dslope H 1 s
  let R : ℂ → ℂ := fun s => (x : ℂ) * (s - 1)⁻¹
  have hac : a ≤ c := by linarith
  have hD (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ H s := by
    apply DifferentiableAt.div (by unfold positivePower; fun_prop) differentiableAt_id
    intro he
    simp [he] at hs
  have hG (s : ℂ) (hs : a ≤ s.re) : ContinuousAt G s := by
    apply ((hg s (hd.trans_le hs)).mul (hD s (ha.trans_le hs))).continuousAt.add
    by_cases h : s = 1
    · subst s
      exact continuousAt_dslope_same.mpr (hD 1 (by simp))
    · exact ((differentiableAt_dslope_of_ne h).mpr (hD s (ha.trans_le hs))).continuousAt
  have heq (s : ℂ) (hs : s ≠ 1) : integrand g x s = G s + R s := by
    have hH : H 1 = (x : ℂ) := by
      simp [H, positivePower, ← Complex.ofReal_exp, Real.exp_log hx]
    rw [show G s = g s * H s + dslope H 1 s from rfl, dslope_of_ne H hs,
      slope_def_field, hH]
    unfold integrand H R
    ring
  have hZ : rectangle G a c T = 0 := by
    have hz := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      G (linePoint a (-T)) (linePoint c T) {1} (countable_singleton _)
    have hC : ContinuousOn G (uIcc a c ×ℂ uIcc (-T) T) := by
      intro s hs
      have hs' : s.re ∈ uIcc a c := hs.1
      rw [uIcc_of_le hac] at hs'
      exact (hG s hs'.1).continuousWithinAt
    have hDiff : ∀ s ∈ (Ioo a c ×ℂ Ioo (-T) T) \ ({1} : Set ℂ),
        DifferentiableAt ℂ G s := by
      intro s hs
      have hs₁ : a < s.re := hs.1.1.1
      exact ((hg s (hd.trans hs₁)).mul (hD s (ha.trans hs₁))).add
        ((differentiableAt_dslope_of_ne (by simpa using hs.2)).mpr (hD s (ha.trans hs₁)))
    have hz' := hz (by simpa using hC)
      (by simpa [min_eq_left hac, max_eq_right hac, show -T ≤ T by linarith] using hDiff)
    simpa [rectangle, horizontal, vertical, linePoint, Complex.mul_im, smul_eq_mul]
      using congrArg Complex.im hz'
  have hVert (b : ℝ) (hb : a ≤ b) (hb₁ : b ≠ 1) :
      vertical (integrand g x) b T = vertical G b T + vertical R b T := by
    have hn (t : ℝ) : linePoint b t ≠ 1 := by
      intro h
      exact hb₁ (by simpa using congrArg Complex.re h)
    have hcont : Continuous (linePoint b) := by unfold linePoint; fun_prop
    have hGc : Continuous (fun t => G (linePoint b t)) :=
      continuous_iff_continuousAt.mpr fun t => (hG _ (by simpa)).comp hcont.continuousAt
    have hRc : Continuous (fun t => R (linePoint b t)) := by
      unfold R
      exact ((hcont.sub continuous_const).inv₀ (fun t => sub_ne_zero.mpr (hn t))).const_mul _
    unfold vertical
    rw [← integral_add (hGc.intervalIntegrable _ _) (hRc.intervalIntegrable _ _)]
    exact integral_congr fun t _ => heq _ (hn t)
  have hHoriz (t : ℝ) (ht : t ≠ 0) :
      horizontal (integrand g x) a c t = horizontal G a c t + horizontal R a c t := by
    have hn (b : ℝ) : linePoint b t ≠ 1 := by
      intro h
      exact ht (by simpa using congrArg Complex.im h)
    have hcont : Continuous (fun b => linePoint b t) := by unfold linePoint; fun_prop
    have hGc : ContinuousOn (fun b => G (linePoint b t)) (uIcc a c) := by
      intro b hb
      rw [uIcc_of_le hac] at hb
      exact ((hG _ (by simpa using hb.1)).comp
        hcont.continuousAt).continuousWithinAt
    have hRc : Continuous (fun b => R (linePoint b t)) := by
      unfold R
      exact ((hcont.sub continuous_const).inv₀ (fun b => sub_ne_zero.mpr (hn b))).const_mul _
    unfold horizontal
    rw [← integral_add (hGc.intervalIntegrable) (hRc.intervalIntegrable _ _)]
    exact integral_congr fun b _ => heq _ (hn b)
  have hrect : rectangle (integrand g x) a c T = rectangle R a c T := by
    unfold rectangle at hZ ⊢
    rw [hVert a le_rfl ha₁.ne, hVert c hac hc.ne', hHoriz T hT.ne', hHoriz (-T) (by linarith)]
    simp only [Complex.add_re, Complex.add_im]
    linarith
  have hpoint (b t : ℝ) : linePoint b t - 1 = linePoint (b - 1) t := by
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im]
  have vR (b : ℝ) : vertical R b T =
      (x : ℂ) * vertical (expKernel 0) (b - 1) T := by
    unfold vertical
    simp [R, hpoint, expKernel, one_div, intervalIntegral.integral_const_mul]
  have hR (t : ℝ) : horizontal R a c t =
      (x : ℂ) * horizontal (expKernel 0) (a - 1) (c - 1) t := by
    unfold horizontal
    let f := fun b => expKernel 0 (linePoint b t)
    have h := intervalIntegral.integral_comp_sub_right (f := f) (a := a) (b := c) 1
    simp only [R, hpoint, intervalIntegral.integral_const_mul]
    change (x : ℂ) * (∫ b in a..c, (linePoint (b - 1) t)⁻¹) = _
    rw [show (fun b => (linePoint (b - 1) t)⁻¹) = fun b => f (b - 1) by
      funext b; simp [f, expKernel, one_div]]
    exact congrArg (fun z : ℂ => (x : ℂ) * z) h
  rw [hrect]
  have hk := rectangle_expKernel_crossing (v := 0) (a := a - 1) (b := c - 1)
    (by linarith) (by linarith) hT
  unfold rectangle at hk ⊢
  rw [hR, hR, vR, vR]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero]
  linear_combination x * hk

private def rightEdge (x : ℝ) : ℝ :=
  1 + (Real.log (3 * x))⁻¹

private theorem one_le_log_scale {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.log (3 * x) := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])

private theorem rightEdge_bounds {x : ℝ} (hx : 2 ≤ x) :
    1 < rightEdge x ∧ rightEdge x ≤ 2 := by
  have hL := one_le_log_scale hx
  unfold rightEdge
  constructor
  · linarith [inv_pos.mpr (show 0 < Real.log (3 * x) by linarith)]
  · linarith [inv_le_one_of_one_le₀ hL]

private theorem rpow_rightEdge {x : ℝ} (hx : 2 ≤ x) :
    x ^ rightEdge x ≤ Real.exp 1 * x := by
  have hx₀ : 0 < x := by linarith
  have hL := one_le_log_scale hx
  have h : Real.log x / Real.log (3 * x) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact Real.log_le_log hx₀ (by linarith)
  rw [rightEdge, Real.rpow_add hx₀, Real.rpow_one, Real.rpow_def_of_pos hx₀,
    ← div_eq_mul_inv, mul_comm x]
  gcongr

private theorem log_height {x t : ℝ} (hx : 2 ≤ x) (ht : |t| ≤ x) :
    Real.log (2 * (3 + |t|)) ≤ 2 * Real.log (3 * x) := by
  rw [show 2 * Real.log (3 * x) = Real.log ((3 * x) ^ (2 : ℕ)) by
    rw [Real.log_pow]; norm_num]
  exact Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (x - 2)])

private def regularPart : ℂ → ℂ :=
  StripDerivSpec.regularizedDerivative (1 : DirichletCharacter ℂ 1)

private theorem strip_data (hstrip : StripDerivSpec.stripBoundStatement)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔ' : Δ ≤ WidthSpec.delta) :
    ∃ C : ℝ, 0 < C ∧
      (∀ s : ℂ, 1 - Δ < s.re → DifferentiableAt ℂ regularPart s) ∧
      (∀ s : ℂ, 1 < s.re → PerronSpec.dirichletSeries coefficients s =
        regularPart s + (s - 1)⁻¹) ∧
      ∀ s : ℂ, 1 - WidthSpec.rho0 Δ ≤ s.re → s.re ≤ 2 →
        ‖regularPart s‖ ≤ C * Real.log (2 * (3 + |s.im|)) := by
  obtain ⟨C, hC, hb⟩ := hstrip Δ hΔ hΔ'
  obtain ⟨hd, he, hn⟩ := hb 1 (1 : DirichletCharacter ℂ 1)
  refine ⟨C, hC, hd, ?_, ?_⟩
  · intro s hs
    have hne : s ≠ 1 := by rintro rfl; simp at hs
    have hh := he s (by linarith) (Or.inr hne)
    rw [DirichletCharacter.LFunction_modOne_eq] at hh
    rw [series_bridge s hs]
    unfold coefficients
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    simp only [ite_true, one_div] at hh
    unfold regularPart
    rw [hh]
    ring
  · intro s h₁ h₂
    simpa [regularPart] using hn s h₁ h₂

private theorem integral_decay {x : ℝ} (hx : 0 < x) :
    (∫ t in -x..x, (1 + |t|)⁻¹) = 2 * Real.log (1 + x) := by
  have hcont : Continuous (fun t : ℝ => (1 + |t|)⁻¹) :=
    (continuous_const.add continuous_abs).inv₀ (fun t : ℝ => ne_of_gt (by positivity : 0 < 1 + |t|))
  have hpos : (∫ t in 0..x, (1 + |t|)⁻¹) = Real.log (1 + x) := by
    calc
      _ = ∫ t in 0..x, (t + 1)⁻¹ := by
        apply integral_congr
        intro t ht
        rw [uIcc_of_le hx.le] at ht
        change (1 + |t|)⁻¹ = (t + 1)⁻¹
        rw [abs_of_nonneg ht.1, add_comm]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right (f := fun t : ℝ => t⁻¹) 1]
        simpa [add_comm] using (integral_inv_of_pos (a := 1) (b := x + 1)
          (by norm_num) (by linarith))
  have hneg : (∫ t in -x..0, (1 + |t|)⁻¹) = ∫ t in 0..x, (1 + |t|)⁻¹ := by
    simpa using (intervalIntegral.integral_comp_neg (a := 0) (b := x)
      (fun t : ℝ => (1 + |t|)⁻¹)).symm
  rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable (-x) 0)
    (hcont.intervalIntegrable 0 x), hneg, hpos, two_mul]

private theorem contour_bound (g : ℂ → ℂ) {C a d : ℝ}
    (hC : 0 < C) (ha : 1 / 2 ≤ a) (ha₁ : a < 1) (hd : d < a)
    (hg : ∀ s : ℂ, d < s.re → DifferentiableAt ℂ g s)
    (hb : ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 →
      ‖g s‖ ≤ C * Real.log (2 * (3 + |s.im|))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
      |(vertical (integrand g x) (rightEdge x) x).re - 2 * Real.pi * x| ≤
        K * x ^ a * Real.log (3 * x) ^ 2 := by
  let B := 2 * C + (1 - a)⁻¹
  let E := Real.exp 1
  refine ⟨6 * B + 4 * (2 * C + 1) * E, by dsimp [B, E]; positivity, ?_⟩
  intro x hx
  let L := Real.log (3 * x)
  let c := rightEdge x
  have hL : 1 ≤ L := one_le_log_scale hx
  have hL₀ : 0 ≤ L := by linarith
  have hx₀ : 0 < x := by linarith
  obtain ⟨hc, hc₂⟩ := rightEdge_bounds hx
  have hac : a ≤ c := by linarith
  have hnorm (u t : ℝ) :
      ‖integrand g x (linePoint u t)‖ ≤
        (‖g (linePoint u t)‖ + ‖linePoint u t - 1‖⁻¹) *
          (x ^ u / ‖linePoint u t‖) := by
    simp only [integrand, norm_div, norm_mul, norm_power hx₀, linePoint_re]
    rw [← mul_div_assoc]
    have hs : ‖g (linePoint u t) + (linePoint u t - 1)⁻¹‖ ≤
        ‖g (linePoint u t)‖ + ‖linePoint u t - 1‖⁻¹ := by
      simpa only [norm_inv] using norm_add_le (g (linePoint u t)) ((linePoint u t - 1)⁻¹)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs
      (by positivity)) (norm_nonneg _)
  have hg' (u t : ℝ) (hu : a ≤ u) (hu' : u ≤ 2) (ht : |t| ≤ x) :
      ‖g (linePoint u t)‖ ≤ 2 * C * L := by
    refine (hb _ (by simpa) (by simpa)).trans ?_
    rw [linePoint_im]
    have h := mul_le_mul_of_nonneg_left (log_height hx ht) hC.le
    linarith
  have hhoriz (t : ℝ) (ht : |t| = x) :
      ‖horizontal (integrand g x) a c t‖ ≤ 2 * ((2 * C + 1) * L * E) := by
    have hpt (u : ℝ) (hu : u ∈ uIcc a c) :
        ‖integrand g x (linePoint u t)‖ ≤ (2 * C + 1) * L * E := by
      rw [uIcc_of_le hac] at hu
      have hs : x ≤ ‖linePoint u t - 1‖ := by
        simpa [Complex.sub_im, ht] using Complex.abs_im_le_norm (linePoint u t - 1)
      have hInv : ‖linePoint u t - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hG : ‖g (linePoint u t)‖ + ‖linePoint u t - 1‖⁻¹ ≤ (2 * C + 1) * L := by
        linarith [hg' u t hu.1 (hu.2.trans hc₂) ht.le]
      have hP : x ^ u / ‖linePoint u t‖ ≤ E := by
        apply (div_le_iff₀ (hx₀.trans_le (ht ▸ norm_linePoint_ge_im u t))).mpr
        calc
          x ^ u ≤ x ^ c := Real.rpow_le_rpow_of_exponent_le (by linarith) hu.2
          _ ≤ E * x := rpow_rightEdge hx
          _ ≤ E * ‖linePoint u t‖ := mul_le_mul_of_nonneg_left
            (ht ▸ norm_linePoint_ge_im u t) (Real.exp_pos _).le
      exact (hnorm u t).trans (mul_le_mul hG hP (by positivity)
        (by positivity))
    unfold horizontal
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => hpt u (uIoc_subset_uIcc hu))).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hac)]
    calc
      _ ≤ ((2 * C + 1) * L * E) * 2 := by
        have : 0 ≤ L := by linarith
        gcongr
        linarith
      _ = _ := by ring
  have hv : ‖vertical (integrand g x) a x‖ ≤ 6 * B * x ^ a * L ^ 2 := by
    have hle (t : ℝ) (ht : t ∈ uIcc (-x) x) :
        ‖integrand g x (linePoint a t)‖ ≤ (3 * B * x ^ a * L) * (1 + |t|)⁻¹ := by
      rw [uIcc_of_le (by linarith)] at ht
      have hs : 1 - a ≤ ‖linePoint a t - 1‖ := by
        simpa [Complex.sub_re, abs_of_neg (show a - 1 < 0 by linarith), neg_sub]
          using Complex.abs_re_le_norm (linePoint a t - 1)
      have hInv := inv_anti₀ (show 0 < 1 - a by linarith) hs
      have hG : ‖g (linePoint a t)‖ + ‖linePoint a t - 1‖⁻¹ ≤ B * L := by
        have h := hg' a t le_rfl (by linarith) (abs_le.mpr ht)
        dsimp [B]
        nlinarith [mul_nonneg (inv_nonneg.mpr (show 0 ≤ 1 - a by linarith))
          (show 0 ≤ L - 1 by linarith)]
      have hn : (1 + |t|) ≤ 3 * ‖linePoint a t‖ := by
        linarith [norm_linePoint_ge_im a t, (abs_le.mp (norm_linePoint_ge_re a t)).2]
      have hP : x ^ a / ‖linePoint a t‖ ≤ 3 * x ^ a * (1 + |t|)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀
          (by linarith [norm_linePoint_ge_re a t, le_abs_self a]) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hx₀.le a)]
      refine (hnorm a t).trans ((mul_le_mul hG hP (by positivity) ?_).trans_eq ?_)
      · have : 0 ≤ L := by linarith
        dsimp [B]
        positivity
      · ring
    unfold vertical
    have hi := intervalIntegral.norm_integral_le_of_norm_le
      (μ := volume) (a := -x) (b := x) (g := fun t => (3 * B * x ^ a * L) * (1 + |t|)⁻¹)
      (by linarith) (Filter.Eventually.of_forall fun t ht =>
        hle t (by rw [uIcc_of_le (by linarith)]; exact Ioc_subset_Icc_self ht))
      ((((continuous_const.add continuous_abs).inv₀
        (fun t : ℝ => ne_of_gt (by positivity : 0 < 1 + |t|))).const_mul
        (3 * B * x ^ a * L)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, integral_decay hx₀] at hi
    refine hi.trans ?_
    have hlog := Real.log_le_log (show 0 < 1 + x by linarith) (show 1 + x ≤ 3 * x by linarith)
    have hcoef : 0 ≤ 3 * B * x ^ a * L := by
      have : 0 ≤ L := by linarith
      dsimp [B]
      positivity
    calc
      _ ≤ (3 * B * x ^ a * L) * (2 * L) :=
        mul_le_mul_of_nonneg_left (by linarith) hcoef
      _ = _ := by ring
  have hr := rectangle_residue g hx₀ (by linarith) ha₁ hc hx₀ hd hg
  unfold rectangle at hr
  rw [show (vertical (integrand g x) c x).re - 2 * Real.pi * x =
    (vertical (integrand g x) a x).re +
      ((horizontal (integrand g x) a c x).im - (horizontal (integrand g x) a c (-x)).im) by
      linarith]
  have h₁ := (Complex.abs_re_le_norm _).trans hv
  have h₂ := (Complex.abs_im_le_norm _).trans (hhoriz x (abs_of_pos hx₀))
  have h₃ := (Complex.abs_im_le_norm _).trans (hhoriz (-x) (by simp [hx₀.le]))
  have hX : 1 ≤ x ^ a := Real.one_le_rpow (by linarith) (by linarith)
  have hLX : L ≤ x ^ a * L ^ 2 := by
    calc
      L ≤ L ^ 2 := by nlinarith
      _ ≤ _ := by exact le_mul_of_one_le_left (sq_nonneg _) hX
  have hcoef : 0 ≤ 4 * (2 * C + 1) * E := by dsimp [E]; positivity
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hLX hcoef]

private theorem mass_eq {c : ℝ} :
    PerronSpec.dirichletSeries coefficients (c : ℂ) =
      (↑(∑' n : ℕ, ‖coefficients (n + 1)‖ * (n + 1 : ℝ) ^ (-c)) : ℂ) := by
  rw [PerronSpec.dirichletSeries, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  have h₀ : (0 : ℝ) < n + 1 := by positivity
  simp [coefficients, positivePower, Complex.norm_real, Real.norm_of_nonneg
    (ArithmeticFunction.vonMangoldt_nonneg (n := n + 1)), Real.rpow_def_of_pos h₀,
    Complex.ofReal_exp, Complex.ofReal_mul]

private theorem far_weight {x : ℝ} (hx : 2 ≤ x) {n : ℕ} (hn : 0 < n)
    (hfar : n ∉ PerronSpec.comparableIntegers x) :
    PerronSpec.weight x (x / n) ≤ (x * Real.log 2)⁻¹ := by
  have hx₀ : 0 < x := by linarith
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hratio : 0 < x / n := div_pos hx₀ hn₀
  have hfar' : (n : ℝ) < x / 2 ∨ 2 * x < n := by
    unfold PerronSpec.comparableIntegers at hfar
    simp only [Finset.mem_Icc, max_le_iff, show 1 ≤ n from hn, true_and,
      Nat.ceil_le, Nat.le_floor_iff (show 0 ≤ 2 * x by linarith)] at hfar
    exact not_and_or.mp hfar |>.imp lt_of_not_ge lt_of_not_ge
  have hlog : Real.log 2 ≤ |Real.log (x / n)| := by
    rcases hfar' with h | h
    · have h' := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
        ((le_div_iff₀ hn₀).mpr (by linarith) : 2 ≤ x / n)
      exact h'.trans (le_abs_self _)
    · have h' := Real.log_le_log hratio ((div_le_iff₀ hn₀).mpr (by linarith) :
          x / n ≤ (2 : ℝ)⁻¹)
      rw [Real.log_inv] at h'
      exact (by linarith : Real.log 2 ≤ -Real.log (x / n)).trans (neg_le_abs _)
  have hne : x / (n : ℝ) ≠ 1 := by
    intro h
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    simp [h] at hlog
    linarith
  rw [PerronSpec.weight, ite_eq_right hne]
  exact (min_le_right _ _).trans
    (inv_anti₀ (mul_pos hx₀ (Real.log_pos (by norm_num))) (by gcongr))

set_option maxHeartbeats 600000 in
open private weight_nonneg weight_le_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Perron in
private theorem perron_error {C a : ℝ} (hC : 0 < C) (ha : a < 1)
    (hseries : ∀ s : ℂ, 1 < s.re → PerronSpec.dirichletSeries coefficients s =
      regularPart s + (s - 1)⁻¹)
    (hb : ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 →
      ‖regularPart s‖ ≤ C * Real.log (2 * (3 + |s.im|))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
      PerronSpec.errorSum coefficients (rightEdge x) x x ≤ K * Real.log (3 * x) ^ 2 := by
  obtain ⟨D, hD, hcomp⟩ := Perron.comparable_weight_bound
  let E := Real.exp 1
  let F := E / Real.log 2
  have hF : 0 ≤ F := by dsimp [F, E]; positivity
  refine ⟨4 * D + F * (2 * C + 1), by positivity, ?_⟩
  intro x hx
  let c := rightEdge x
  let L := Real.log (3 * x)
  let Q := PerronSpec.comparableIntegers x
  let A := fun n : ℕ => ‖coefficients n‖ * (n : ℝ) ^ (-c)
  let W := fun n : ℕ => PerronSpec.weight x (x / n)
  let N := fun n : ℕ => if n ∈ Q then (4 * L) * W n else 0
  let M := fun n : ℕ => x ^ c * A n * W n
  have hx₀ : 0 < x := by linarith
  have hL : 1 ≤ L := one_le_log_scale hx
  have hL₀ : 0 ≤ L := by linarith
  obtain ⟨hc, hc₂⟩ := rightEdge_bounds hx
  have hAsh : Summable (fun n : ℕ => A (n + 1)) := by
    simpa only [A, Nat.cast_add, Nat.cast_one, PerronSpec.absolutelyConvergent, c]
      using abs_convergent hc
  have hAs : Summable A := hAsh.comp_nat_add (k := 1)
  have hA0 : A 0 = 0 := by simp [A, coefficients]
  have hA_shift : (∑' n, A n) = ∑' n : ℕ, A (n + 1) := by
    have h := tsum_eq_zero_add' (f := A) hAsh
    rw [hA0, zero_add] at h
    exact h
  have hmass : (∑' n, A n) ≤ (2 * C + 1) * L := by
    have he : (↑(∑' n, A n) : ℂ) = regularPart (c : ℂ) + ((c : ℂ) - 1)⁻¹ := by
      rw [hA_shift]
      simpa only [A, Nat.cast_add, Nat.cast_one, ← mass_eq] using
        hseries (c : ℂ) (by simpa only [Complex.ofReal_re] using hc)
    have hzz : ‖((c : ℂ) - 1)‖⁻¹ = L := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hc.le)]
      simp [rightEdge, L]
    rw [← Real.norm_of_nonneg (tsum_nonneg (fun n => by dsimp [A]; positivity)),
      ← Complex.norm_real, he]
    calc
      _ ≤ ‖regularPart (c : ℂ)‖ + ‖((c : ℂ) - 1)⁻¹‖ := norm_add_le _ _
      _ ≤ _ := by
        have h := hb (c : ℂ) (by simpa using ha.le.trans hc.le) (by simpa)
        have hlog := log_height hx (t := 0) (by simpa using hx₀.le)
        simp only [Complex.ofReal_im] at hlog h ⊢
        rw [norm_inv, hzz]
        have := mul_le_mul_of_nonneg_left hlog hC.le
        nlinarith
  have hW0 (n : ℕ) : 0 ≤ W n := weight_nonneg hx₀.le _
  have hA (n : ℕ) : 0 ≤ A n := by dsimp [A]; positivity
  have hM : Summable M := (hAs.mul_left (x ^ c)).of_nonneg_of_le
    (fun n => mul_nonneg (mul_nonneg (Real.rpow_nonneg hx₀.le c) (hA n)) (hW0 n))
    (fun n => mul_le_of_le_one_right (by positivity) (weight_le_one _ _))
  have hN : Summable N := summable_of_ne_finset_zero (s := Q) fun n hn => by simp [N, hn]
  have hpoint (n : ℕ) : M n ≤ N n + F * A n := by
    by_cases hQ : n ∈ Q
    · rw [show N n = 4 * L * W n by simp [N, hQ]]
      have hn := (Finset.mem_Icc.mp hQ)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_max_left _ _).trans hn.1
      have hn1 : x / 2 ≤ (n : ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans hn.1)
      have hn2 : (n : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by positivity)).mp hn.2
      have hpower : (x / (n : ℝ)) ^ c ≤ 4 := calc
        _ ≤ (2 : ℝ) ^ c := Real.rpow_le_rpow (by positivity)
          ((div_le_iff₀ hn0).2 (by linarith)) (by linarith)
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc₂
        _ = 4 := by norm_num
      have hcoef : ‖coefficients n‖ ≤ L := by
        simp only [coefficients, Complex.norm_real, Real.norm_of_nonneg
          ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log hn0 (by linarith))
      have hval : x ^ c * A n = ‖coefficients n‖ * (x / (n : ℝ)) ^ c := by
        dsimp only [A]
        rw [Real.div_rpow hx₀.le hn0.le, Real.rpow_neg hn0.le, div_eq_mul_inv]
        ring
      calc
        M n ≤ 4 * L * W n := by
          change x ^ c * A n * W n ≤ _
          rw [hval, mul_comm 4 L]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hcoef hpower (by positivity) (by linarith)) (hW0 n)
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hF (hA n))
    · simp only [N, ite_eq_right hQ, zero_add]
      obtain rfl | hn := n.eq_zero_or_pos
      · simp [M, hA0]
      · have hw := far_weight hx hn hQ
        calc
          M n ≤ (E * x * A n) * (x * Real.log 2)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (rpow_rightEdge hx) (hA n))
              hw (hW0 n) (by dsimp [E]; positivity)
          _ = F * A n := by
            dsimp [F]
            field_simp
  have hsumN : (∑' n, N n) ≤ (4 * D) * L ^ 2 := by
    rw [tsum_eq_sum (s := Q) (fun n hn => by simp [N, hn])]
    have he : (∑ n ∈ Q, N n) = 4 * L * ∑ n ∈ Q, W n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n hn => by simp [N, hn]
    rw [he]
    have hcount : (∑ n ∈ Q, W n) ≤ D * L := by
      have h := hcomp x x (by linarith) le_rfl
      rw [div_self hx₀.ne', mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by linarith)) hD.le)
    calc
      _ ≤ 4 * L * (D * L) := mul_le_mul_of_nonneg_left hcount (by linarith)
      _ = _ := by ring
  have he : PerronSpec.errorSum coefficients c x x = ∑' n, M n := by
    have h := tsum_eq_zero_add' (f := M) (hM.comp_injective Nat.succ_injective)
    rw [show M 0 = 0 by simp [M, hA0], zero_add] at h
    rw [h, PerronSpec.errorSum]
    refine tsum_congr fun n => ?_
    have hn : 0 ≤ (n + 1 : ℝ) := by positivity
    simp only [M, W, A, Nat.cast_add, Nat.cast_one]
    rw [Real.div_rpow hx₀.le hn, Real.rpow_neg hn, div_eq_mul_inv]
    ring
  rw [he]
  calc
    _ ≤ ∑' n, (N n + F * A n) := hM.tsum_le_tsum hpoint (hN.add (hAs.mul_left F))
    _ = (∑' n, N n) + F * (∑' n, A n) := by
      rw [hN.tsum_add (hAs.mul_left F), tsum_mul_left]
    _ ≤ (4 * D) * L ^ 2 + F * ((2 * C + 1) * L) :=
      add_le_add hsumN (mul_le_mul_of_nonneg_left hmass hF)
    _ ≤ (4 * D + F * (2 * C + 1)) * L ^ 2 := by
      rw [add_mul (4 * D) (F * (2 * C + 1)), add_le_add_iff_left, ← mul_assoc F]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem psiPowerSaving_conditional (hstrip : StripDerivSpec.stripBoundStatement) :
    PrimeEstimatesSpec.psiPowerSavingStatement := by
  intro Δ hΔ hΔ'
  let ρ := WidthSpec.rho0 Δ
  let a := 1 - ρ
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρ' : ρ ≤ 1 / 16 := min_le_right _ _
  have hρΔ : ρ < Δ := (min_le_left _ _).trans_lt (by linarith)
  have ha : 1 / 2 ≤ a := by dsimp [a]; linarith
  have ha₁ : a < 1 := by dsimp [a]; linarith
  have hd : 1 - Δ < a := by dsimp [a]; linarith
  obtain ⟨C, hC, hdiff, hseries, hb⟩ := strip_data hstrip hΔ hΔ'
  obtain ⟨K, hK, hcontour⟩ := contour_bound regularPart hC ha ha₁ hd hdiff hb
  obtain ⟨J, hJ, herror⟩ := perron_error hC ha₁ hseries hb
  obtain ⟨P, hP, hperron⟩ := Perron.truncated_formula
  refine ⟨P * J + K, by positivity, ?_⟩
  intro x hx
  let c := rightEdge x
  let L := Real.log (3 * x)
  let D := 2 * Real.pi
  let V := vertical (integrand regularPart x) c x
  have hD : 1 ≤ D := by dsimp [D]; linarith [Real.pi_gt_three]
  have hD₀ : 0 < D := by linarith
  have hx₀ : 0 < x := by linarith
  have hc : 1 < c := (rightEdge_bounds hx).1
  have hvert : PerronSpec.verticalTerm coefficients c x x = V / (D : ℂ) := by
    unfold PerronSpec.verticalTerm V vertical
    congr 1
    apply integral_congr
    intro t _
    simp only [integrand, hseries (linePoint c t) (by simpa only [linePoint_re] using hc)]
  have hp := hperron coefficients c x x (by linarith) (by linarith) hx₀ (abs_convergent hc)
  rw [partial_sum, hvert] at hp
  have hPerron : |Chebyshev.psi x - V.re / D| ≤ P * J * L ^ 2 := by
    have h := (Complex.abs_re_le_norm ((Chebyshev.psi x : ℂ) - V / (D : ℂ))).trans hp
    rw [Complex.sub_re, Complex.ofReal_re, Complex.div_ofReal_re] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (herror x hx) hP.le).trans_eq (by ring))
  have hContour : |V.re / D - x| ≤ K * x ^ a * L ^ 2 := by
    rw [show V.re / D - x = (V.re - D * x) / D by field_simp]
    rw [abs_div, abs_of_pos hD₀]
    exact (div_le_self (abs_nonneg _) hD).trans (hcontour x hx)
  have hXa : 1 ≤ x ^ a := Real.one_le_rpow (by linarith) (by linarith)
  change |Chebyshev.psi x - x| ≤ (P * J + K) * x ^ a * L ^ 2
  calc
    _ ≤ |Chebyshev.psi x - V.re / D| + |V.re / D - x| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (Chebyshev.psi x - V.re / D) (V.re / D - x)
    _ ≤ P * J * L ^ 2 + K * x ^ a * L ^ 2 := add_le_add hPerron hContour
    _ ≤ _ := by
      rw [add_mul, add_mul, add_le_add_iff_right]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (mul_nonneg hP.le hJ) hXa) (sq_nonneg _)

theorem dyadicPrimes_conditional (hstrip : StripDerivSpec.stripBoundStatement) :
    PrimeEstimatesSpec.dyadicPrimesStatement := by
  have hd : 0 < WidthSpec.delta := by norm_num [WidthSpec.delta]
  have hr : 0 < WidthSpec.rho0 WidthSpec.delta := lt_min (by linarith) (by norm_num)
  exact Ordinary.dyadicPrimes _ hr (min_le_right _ _)
    (psiPowerSaving_conditional hstrip WidthSpec.delta hd le_rfl)

end
end LocalUniformity.PrimeEstimates

theorem _root_.«LocalUniformity».«PrimeEstimates».«dyadicPrimes» : _root_.«LocalUniformity».«PrimeEstimatesSpec».«dyadicPrimesStatement» :=
  @_root_.«LocalUniformity».«PrimeEstimates».«dyadicPrimes_conditional» (@_root_.«LocalUniformity».«StripDeriv».«stripBound»)
theorem _root_.«LocalUniformity».«PrimeEstimates».«primeProduct» : _root_.«LocalUniformity».«PrimeEstimatesSpec».«primeProductStatement» :=
  @_root_.«LocalUniformity».«PrimeEstimates».«primeProduct_conditional»
theorem _root_.«LocalUniformity».«PrimeEstimates».«psiPowerSaving» : _root_.«LocalUniformity».«PrimeEstimatesSpec».«psiPowerSavingStatement» :=
  @_root_.«LocalUniformity».«PrimeEstimates».«psiPowerSaving_conditional» (@_root_.«LocalUniformity».«StripDeriv».«stripBound»)
theorem _root_.«LocalUniformity».«PrimeEstimates».«reciprocalMertens» : _root_.«LocalUniformity».«PrimeEstimatesSpec».«reciprocalMertensStatement» :=
  @_root_.«LocalUniformity».«PrimeEstimates».«reciprocalMertens_conditional»
