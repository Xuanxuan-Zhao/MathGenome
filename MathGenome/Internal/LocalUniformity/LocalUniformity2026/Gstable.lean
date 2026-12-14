import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gstable
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Ghal
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CommonIntegral
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MaxKernel
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ghal
namespace LocalUniformity.Gstable

open Complex Set Filter MeasureTheory
open GstableSpec GhalSpec CommonIntegralSpec LongConvolutionSpec MaxKernelSpec
open PerronSpec (positivePower)

open private vertical_re vertical_im abscissa_gt norm_dirichlet_le_zeta zeta_real_bounds
  dirichlet_differentiable norm_difference_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.MaxKernel
open private continuousOn_integral_prod integral₂_mono contourIntegrand continuousOn_contour
  summable_rough large_scales from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CommonIntegral

noncomputable section

private def phase (X β : ℝ) : ℂ := positivePower X (vertical 0 (-β))

private def multiplier (L w β : ℝ) (p : (ℝ × ℝ) × ℝ) : ℂ :=
  1 - positivePower w (vertical (p.1.1 + p.1.2 - 1 / L) (β - p.2))

private theorem continuous_multiplier (L w β : ℝ) : Continuous (multiplier L w β) := by
  unfold multiplier positivePower vertical
  fun_prop

private theorem norm_positivePower (z : ℝ) (s : ℂ) :
    ‖positivePower z s‖ = Real.exp (Real.log z * s.re) := by
  simp [positivePower, Complex.norm_exp]

private theorem norm_normalization {z : ℝ} (hz : 0 < z) (β : ℝ) :
    ‖positivePower z (vertical (-1) (-β))‖ = z⁻¹ := by
  rw [norm_positivePower, vertical_re, mul_neg_one, Real.exp_neg, Real.exp_log hz]

private theorem power_cpow {w : ℝ} (hw : 0 < w) (s : ℂ) :
    (w : ℂ) ^ s = positivePower w s := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne'),
    ← Complex.ofReal_log hw.le]
  rfl

private theorem integrand_normalization {X w : ℝ} (hX : 0 < X) (hw : 0 < w)
    (α u t β : ℝ) :
    let q := onLine (integrationLine X) t - (α : ℂ) - (u : ℂ)
    positivePower X (vertical (-1) (-β)) * positivePower X q -
      positivePower (X / w) (vertical (-1) (-β)) * positivePower (X / w) q =
    (phase X β / (X : ℂ)) * positivePower X q *
      multiplier (Real.log X) w β ((α, u), t) := by
  dsimp only
  let q := onLine (integrationLine X) t - (α : ℂ) - (u : ℂ)
  let b := vertical (-1) (-β)
  have hb : b = vertical 0 (-β) - 1 := by
    apply Complex.ext <;> simp [b, vertical_re, vertical_im]
  have hq : -(b + q) = vertical (α + u - 1 / Real.log X) (β - t) := by
    apply Complex.ext <;>
      simp [b, q, onLine, vertical, integrationLine, Complex.mul_re, Complex.mul_im] <;> ring
  have h₁ : positivePower X b = phase X β / (X : ℂ) := by
    rw [hb, positivePower, mul_sub, Complex.exp_sub, mul_one,
      ← Complex.ofReal_exp, Real.exp_log hX]
    rfl
  have h₂ : positivePower (X / w) b * positivePower (X / w) q =
      (positivePower X b * positivePower X q) * positivePower w (-(b + q)) := by
    unfold positivePower
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      Real.log_div hX.ne' hw.ne', Complex.ofReal_sub]
    congr 1
    ring
  change positivePower X b * positivePower X q - _ = _
  rw [h₂, hq, h₁]
  unfold multiplier
  ring

private theorem norm_dirichlet_bound {f : ArithmeticSequence} (hf : OneBounded f)
    {L u t : ℝ} (hL : 2 ≤ L) (hu : 0 ≤ u) (hu' : u ≤ 1 / 4) :
    ‖EulerSpec.dirichletSeries f (vertical (abscissa L + u) t)‖ ≤
      2 * (1 / L + u)⁻¹ := by
  have h₀ : 0 < 1 / L + u := by positivity
  have hs : 1 < abscissa L + u := by unfold abscissa; linarith
  have hF := norm_dirichlet_le_zeta hf (s := vertical (abscissa L + u) t)
    (by rwa [vertical_re])
  rw [vertical_re] at hF
  refine hF.trans ((Complex.re_le_norm _).trans ((zeta_real_bounds hs).2.trans ?_))
  rw [show abscissa L + u - 1 = 1 / L + u by unfold abscissa; ring, one_div]
  have h₁ : 1 / L ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL
  have h₂ : 1 ≤ (1 / L + u)⁻¹ := (one_le_inv₀ h₀).2 (by linarith)
  linarith

private theorem exp_difference {x : ℝ} (hx : |x| ≤ 4) :
    ‖Complex.exp (x : ℂ) - 1‖ ≤
      (1 + Real.exp 1 + Real.exp 2 + Real.exp 3) * |x| := by
  let e := Complex.exp ((x / 4 : ℝ) : ℂ)
  have he : Complex.exp (x : ℂ) = e ^ 4 := by
    dsimp only [e]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hb : ‖e - 1‖ ≤ |x| / 2 := by
    dsimp only [e]
    have h := Complex.norm_exp_sub_one_le (x := ((x / 4 : ℝ) : ℂ)) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
      norm_num
      linarith)
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_div, show |(4 : ℝ)| = 4 by norm_num,
      show ∀ z : ℝ, 2 * (z / 4) = z / 2 by intro z; ring] using h
  have hn : ‖e‖ ≤ Real.exp 1 := by
    dsimp only [e]
    rw [Complex.norm_exp, Complex.ofReal_re]
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self x])
  have hn' (n : ℕ) : ‖e ^ n‖ ≤ Real.exp (n : ℝ) := by
    rw [norm_pow]
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (norm_nonneg e) hn n
  rw [he, show e ^ 4 - 1 = (e - 1) * (1 + e + e^2 + e^3) by ring, norm_mul]
  have hb' : ‖1 + e + e^2 + e^3‖ ≤ 1 + Real.exp 1 + Real.exp 2 + Real.exp 3 :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (by simpa using add_le_add_left hn 1))
        (by simpa using hn' 2))) (by simpa using hn' 3))
  calc
    _ ≤ |x| * (1 + Real.exp 1 + Real.exp 2 + Real.exp 3) :=
      mul_le_mul (hb.trans (by linarith [abs_nonneg x])) hb' (norm_nonneg _) (abs_nonneg x)
    _ = _ := mul_comm _ _

private theorem box_sub {η T : ℝ} (hη : 0 ≤ η) (hT : 0 ≤ T)
    {F G : (ℝ × ℝ) × ℝ → ℂ}
    (hF : ContinuousOn F ((Icc 0 η ×ˢ Icc 0 η) ×ˢ Icc (-T) T))
    (hG : ContinuousOn G ((Icc 0 η ×ˢ Icc 0 η) ×ˢ Icc (-T) T)) :
    (∫ a in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, ∫ t in -T..T, F ((a, u), t)) -
      (∫ a in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, ∫ t in -T..T, G ((a, u), t)) =
    (∫ a in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, ∫ t in -T..T,
      F ((a, u), t) - G ((a, u), t)) := by
  have hTT : -T ≤ T := by linarith
  have hSlice {P : Type} [TopologicalSpace P] {A : Set P} {g : P × ℝ → ℂ} {a b : ℝ}
      (hab : a ≤ b) (hg : ContinuousOn g (A ×ˢ Icc a b)) {p : P} (hp : p ∈ A) :
      IntervalIntegrable (fun t => g (p, t)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hg.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hp, ht⟩)
  have hFt := continuousOn_integral_prod hTT hF
  have hGt := continuousOn_integral_prod hTT hG
  have hFu := continuousOn_integral_prod hη hFt
  have hGu := continuousOn_integral_prod hη hGt
  have hOuter {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 η)) :
      IntervalIntegrable g volume 0 η :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hη] using hg)
  rw [← intervalIntegral.integral_sub (hOuter hFu) (hOuter hGu)]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [uIcc_of_le hη] at ha
  dsimp only
  have hFa := hSlice (g := fun p : ℝ × ℝ => ∫ t in -T..T, F (p, t)) hη hFt ha
  have hGa := hSlice (g := fun p : ℝ × ℝ => ∫ t in -T..T, G (p, t)) hη hGt ha
  refine (intervalIntegral.integral_sub hFa hGa).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hη] at hu
  exact (intervalIntegral.integral_sub (hSlice hTT hF ⟨ha, hu⟩)
    (hSlice hTT hG ⟨ha, hu⟩)).symm

private theorem contour_difference {f : ArithmeticSequence} {X y w β : ℝ}
    (hX : 0 < X) (hw : 0 < w) (hη : 0 ≤ shiftLimit y)
    (hT : 0 ≤ truncationHeight X)
    (hS : LSeriesSummable (smoothPart f y) ((integrationLine X - 2 * shiftLimit y : ℝ) : ℂ))
    (hR : LSeriesSummable (roughPart f y) (integrationLine X : ℂ))
    (hpos : 0 < integrationLine X - 2 * shiftLimit y) :
    positivePower X (vertical (-1) (-β)) * verticalIntegral f X y X -
      positivePower (X / w) (vertical (-1) (-β)) * verticalIntegral f X y (X / w) =
    phase X β * multiplierIntegral f X y (multiplier (Real.log X) w β) := by
  let k := positivePower X (vertical (-1) (-β))
  let l := positivePower (X / w) (vertical (-1) (-β))
  let η := shiftLimit y
  let T := truncationHeight X
  let V := multiplier (Real.log X) w β
  let F := fun p : (ℝ × ℝ) × ℝ => contourIntegrand f X y X p.1.1 p.1.2 p.2
  let G := fun p : (ℝ × ℝ) × ℝ => contourIntegrand f X y (X / w) p.1.1 p.1.2 p.2
  let J := fun H : (ℝ × ℝ) × ℝ → ℂ =>
    ∫ a in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, ∫ t in -T..T, H ((a, u), t)
  have Jscale (b : ℂ) (H : (ℝ × ℝ) × ℝ → ℂ) : J (fun p => b * H p) = b * J H := by
    unfold J
    simp_rw [intervalIntegral.integral_const_mul]
  have Jsub : J (fun p => k * F p) - J (fun p => l * G p) =
      J (fun p => k * F p - l * G p) :=
    box_sub hη hT ((continuousOn_contour f X y X hS hR hpos).const_mul k)
      ((continuousOn_contour f X y (X / w) hS hR hpos).const_mul l)
  change k * (J F / (Real.pi : ℂ)) - l * (J G / (Real.pi : ℂ)) =
    phase X β * (J (fun p => F p * V p) / ((Real.pi : ℂ) * (X : ℂ)))
  have pointwise (a u t : ℝ) :
      k * F ((a, u), t) - l * G ((a, u), t) =
        (phase X β / (X : ℂ)) * (F ((a, u), t) * V ((a, u), t)) := by
    have h := integrand_normalization hX hw a u t β
    dsimp only [k, l, F, G, V, contourIntegrand] at *
    linear_combination (norm := ring_nf) h *
      (smoothSeries f y (onLine (integrationLine X) t - (a : ℂ) - (u : ℂ)) *
        roughSeries f y (onLine (integrationLine X) t + (u : ℂ)) *
        roughPolynomial f X y (onLine (integrationLine X) t - (u : ℂ)) *
        roughPolynomial f X y (onLine (integrationLine X) t + (u : ℂ)) /
        (onLine (integrationLine X) t - (a : ℂ) - (u : ℂ)))
  calc
    _ = (k * J F - l * J G) / (Real.pi : ℂ) := by ring
    _ = J (fun p => k * F p - l * G p) / (Real.pi : ℂ) := by rw [← Jscale, ← Jscale, Jsub]
    _ = J (fun p => (phase X β / (X : ℂ)) * (F p * V p)) / (Real.pi : ℂ) := by
      congr 1
      unfold J
      refine intervalIntegral.integral_congr (fun a _ => intervalIntegral.integral_congr
        (fun u _ => intervalIntegral.integral_congr (fun t _ => ?_)))
      exact pointwise a u t
    _ = _ := by
      rw [Jscale (phase X β / (X : ℂ)) (fun p => F p * V p)]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

private theorem ratio_bound {f : ArithmeticSequence} {L w β η α u t r : ℝ}
    (hL : 2 ≤ L) (hw : Admissible L w) (hη : η ≤ 1 / 4)
    (ha : α ∈ Icc 0 η) (hu : u ∈ Icc 0 η)
    (hlogw : η * Real.log w ≤ 1) (hr : 1 ≤ L * r)
    (hf : OneBounded f)
    {Ci Ce : ℝ} (hCi : 0 < Ci) (hCe : 0 < Ce)
    (hi : |t| ≤ L / 2 → ‖difference f L w β u t‖ ≤ Ci * (L * r + u))
    (he : L / 2 < |t| → ‖difference f L w β u t / vertical (abscissa L + u) t‖ ≤ Ce) :
    ‖EulerSpec.dirichletSeries f (vertical (abscissa L + u) t) * multiplier L w β ((α, u), t) /
     vertical (abscissa L + u) t‖ ≤
      (2 * Ci + Ce) * (L * r) +
        (2 * (1 + Real.exp 1 + Real.exp 2 + Real.exp 3)) *
          (α * (1 / L + u)⁻¹ + 2) * Real.log w := by
  let s := vertical (abscissa L + u) t
  let F := EulerSpec.dirichletSeries f s
  let B := (1 / L + u)⁻¹
  let M := 1 + Real.exp 1 + Real.exp 2 + Real.exp 3
  let v := positivePower w (vertical (-u) (β - t))
  let x := Real.log w * (α + 2 * u - 1 / L)
  have hw₀ : 0 < w := zero_lt_one.trans_le hw.1
  have hd : 0 < 1 / L := by positivity
  have hB₀ : 0 < 1 / L + u := by linarith [hu.1]
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlogs : 0 ≤ Real.log w := Real.log_nonneg hw.1
  have hlogs' : Real.log w ≤ L / 3 := by
    simpa only [Real.log_exp] using Real.log_le_log hw₀ hw.2
  have hs : 1 ≤ ‖s‖ := by
    refine le_trans ?_ (Complex.re_le_norm s)
    dsimp only [s]
    rw [vertical_re]
    unfold abscissa
    linarith [hu.1]
  have hv : ‖v‖ ≤ 1 := by
    dsimp only [v]
    rw [norm_positivePower, vertical_re, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hlogs (neg_nonpos.mpr hu.1)
  have hxa : |x| ≤ 4 := by
    apply abs_le.mpr
    have hld : Real.log w * (1 / L) ≤ 1 / 3 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have hα : Real.log w * α ≤ 1 :=
      (mul_le_mul_of_nonneg_left ha.2 hlogs).trans (by simpa [mul_comm] using hlogw)
    have hu₂ : Real.log w * u ≤ 1 :=
      (mul_le_mul_of_nonneg_left hu.2 hlogs).trans (by simpa [mul_comm] using hlogw)
    dsimp [x]
    constructor <;> nlinarith [mul_nonneg hlogs ha.1, mul_nonneg hlogs hu.1, mul_nonneg hlogs hd.le]
  have hxb : |x| ≤ (α + 2 * (1 / L + u)) * Real.log w := by
    dsimp only [x]
    rw [abs_mul, abs_of_nonneg hlogs, mul_comm (Real.log w)]
    gcongr
    apply abs_le.mpr
    constructor <;> linarith [ha.1, hu.1]
  have hpow : positivePower w (vertical (α + u - 1 / L) (β - t)) =
      v * Complex.exp (x : ℂ) := by
    dsimp only [v]
    rw [positivePower, positivePower, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;>
      simp [vertical, x, Complex.mul_re, Complex.mul_im]
    all_goals ring
  have hbase : ‖F * (1 - v) / s‖ ≤ (2 * Ci + Ce) * (L * r) := by
    have hident : F * (1 - v) = difference f L w β u t := by
      unfold F v difference s
      rw [power_cpow hw₀]
    rw [hident]
    by_cases ht : |t| ≤ L / 2
    · rw [norm_div]
      calc
        _ ≤ ‖difference f L w β u t‖ := div_le_self (norm_nonneg _) hs
        _ ≤ Ci * (L * r + u) := hi ht
        _ ≤ (2 * Ci + Ce) * (L * r) := by
          have h₁ : u ≤ L * r := by linarith [hu.2]
          have h₂ := mul_le_mul_of_nonneg_left h₁ hCi.le
          nlinarith [mul_nonneg hCe.le (zero_le_one.trans hr)]
    · exact (he (lt_of_not_ge ht)).trans (by
        nlinarith [mul_nonneg hCi.le (zero_le_one.trans hr),
          mul_le_mul_of_nonneg_left hr hCe.le])
  have herr : ‖F * v * (1 - Complex.exp (x : ℂ)) / s‖ ≤
      (2 * M) * (α * B + 2) * Real.log w := by
    rw [norm_div, norm_mul, norm_mul, norm_sub_rev 1]
    have hF : ‖F‖ ≤ 2 * B := norm_dirichlet_bound hf hL hu.1 (hu.2.trans hη)
    have hFv : ‖F‖ * ‖v‖ ≤ 2 * B :=
      (mul_le_mul_of_nonneg_left hv (norm_nonneg F)).trans (by simpa using hF)
    have hh := (exp_difference hxa).trans (mul_le_mul_of_nonneg_left hxb hM)
    calc
      _ ≤ ‖F‖ * ‖v‖ * ‖Complex.exp (x : ℂ) - 1‖ :=
        div_le_self (by positivity) hs
      _ ≤ (2 * B) * (M * ((α + 2 * (1 / L + u)) * Real.log w)) :=
        mul_le_mul hFv hh (norm_nonneg _) (by dsimp [B]; positivity)
      _ = _ := by
        have hBB : B * (1 / L + u) = 1 := inv_mul_cancel₀ hB₀.ne'
        linear_combination (norm := ring_nf) hBB * (4 * M * Real.log w)
  change ‖F * (1 - positivePower w _) / s‖ ≤ _
  rw [hpow, show F * (1 - v * Complex.exp (x : ℂ)) / s =
    F * (1 - v) / s + F * v * (1 - Complex.exp (x : ℂ)) / s by ring]
  exact (norm_add_le _ _).trans (add_le_add hbase herr)

private def ratioMaximum (f : ArithmeticSequence) (L T w β : ℝ) (p : ℝ × ℝ) : ℝ :=
  heightMaximum T (fun t => let s := vertical (abscissa L + p.2) t
    ‖EulerSpec.dirichletSeries f s * multiplier L w β (p, t) / s‖)

private theorem ratioMaximum_continuous {f : ArithmeticSequence} (hf : OneBounded f)
    {L T w β η : ℝ} (hL : 0 < L) :
    ContinuousOn (ratioMaximum f L T w β) (Icc 0 η ×ˢ Icc 0 η) := by
  let s : (ℝ × ℝ) × ℝ → ℂ := fun p => vertical (abscissa L + max p.1.2 0) p.2
  have hs : Continuous s := by unfold s vertical; fun_prop
  have hsr (p : (ℝ × ℝ) × ℝ) : 1 < (s p).re := by
    dsimp only [s]
    rw [vertical_re]
    exact (abscissa_gt hL).trans_le (le_add_of_nonneg_right (le_max_right _ _))
  let g : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    ‖EulerSpec.dirichletSeries f (s p) * multiplier L w β p / s p‖
  have hF : Continuous (fun p => EulerSpec.dirichletSeries f (s p)) :=
    (dirichlet_differentiable f hf).continuousOn.comp_continuous hs hsr
  have hg : Continuous g :=
    ((hF.mul (continuous_multiplier _ _ _)).div hs
      (fun p => Complex.ne_zero_of_re_pos (zero_lt_one.trans (hsr p)))).norm
  refine ((isCompact_Icc (a := -T) (b := T)).continuous_sSup
    (f := fun p t => g (p, t)) hg).continuousOn.congr ?_
  intro p hp
  simp only [ratioMaximum, heightMaximum, g, s, max_eq_left hp.2.1]

private theorem exponential_mass {L η : ℝ} (hL : 0 < L) :
    (∫ a in (0 : ℝ)..η, Real.exp (-(L / 2) * a)) ≤ 2 / L := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) (by linarith),
    mul_zero, integral_exp, Real.exp_zero]
  have h : (-(L / 2))⁻¹ = -(2 / L) := by field_simp
  rw [h, smul_eq_mul]
  nlinarith [mul_nonneg (show 0 ≤ 2 / L by positivity) (Real.exp_pos (-(L / 2) * η)).le]

private theorem shift_mass {L η : ℝ} (hL : 2 ≤ L) (hη : 0 ≤ η) (hη' : η ≤ 1 / 4) :
    (∫ u in (0 : ℝ)..η, (1 / L + u)⁻¹) ≤ Real.log L := by
  have hL₀ : 0 < L := by linarith
  have hd : 0 < 1 / L := by positivity
  simp_rw [add_comm (1 / L)]
  rw [intervalIntegral.integral_comp_add_right (fun u : ℝ => u⁻¹), zero_add, integral_inv]
  · apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ hd).mpr
    rw [mul_one_div_cancel hL₀.ne']
    calc
      _ ≤ 1 / 4 + 1 / 2 := add_le_add hη' (one_div_le_one_div_of_le (by norm_num) hL)
      _ ≤ 1 := by norm_num
  · rw [uIcc_of_le (by linarith)]
    exact fun h => hd.not_ge h.1

private theorem integrate_maximum {f : ArithmeticSequence} (hf : OneBounded f)
    {X L w β η T K r : ℝ} (hX : 0 < X) (hLX : L = Real.log X)
    (hL : 2 ≤ L) (hη : 0 ≤ η) (hη' : η ≤ 1 / 4) (hT : 0 ≤ T)
    (hK : 0 ≤ K) (hr : 0 ≤ r)
    (H : ∀ α u, α ∈ Icc 0 η → u ∈ Icc 0 η → ∀ t ∈ Icc (-T) T,
      let s := vertical (abscissa L + u) t
      Real.exp (-L * α) *
        ‖EulerSpec.dirichletSeries f s * multiplier L w β ((α, u), t) / s‖ ≤
        K * (L * r) * Real.exp (-(L / 2) * α)) :
    (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η,
        X ^ (-α) * reciprocalShift X u * ratioMaximum f L T w β (α, u)) ≤
      2 * K * r * Real.log L := by
  have hL₀ : 0 < L := by linarith
  let B := fun u : ℝ => (1 / L + u)⁻¹
  let E := fun α : ℝ => Real.exp (-(L / 2) * α)
  have hB (u : ℝ) (hu : u ∈ Icc 0 η) : 0 < 1 / L + u :=
    add_pos_of_pos_of_nonneg (by positivity) hu.1
  have hBc : ContinuousOn (fun p : ℝ × ℝ => B p.2) (Icc 0 η ×ˢ Icc 0 η) :=
    (continuous_const.add continuous_snd).continuousOn.inv₀ (fun p hp => (hB p.2 hp.2).ne')
  have hEc : Continuous fun p : ℝ × ℝ => E p.1 := by unfold E; fun_prop
  have hd : ∀ α : ℝ, X ^ (-α) = Real.exp (-L * α) := by
    intro α
    rw [Real.rpow_def_of_pos hX, hLX]
    congr 1
    ring
  have Hmax : ∀ α u, α ∈ Icc 0 η → u ∈ Icc 0 η →
      Real.exp (-L * α) * ratioMaximum f L T w β (α, u) ≤ K * (L * r) * E α := by
    intro α u ha hu
    let s := fun t => vertical (abscissa L + u) t
    have hs : Continuous s := by unfold s vertical; fun_prop
    have hsr (t : ℝ) : 1 < (s t).re := by
      dsimp only [s]
      rw [vertical_re]
      exact (abscissa_gt hL₀).trans_le (le_add_of_nonneg_right hu.1)
    have hg : Continuous (fun t =>
        ‖EulerSpec.dirichletSeries f (s t) * multiplier L w β ((α, u), t) / s t‖) :=
      ((((dirichlet_differentiable f hf).continuousOn.comp_continuous hs hsr).mul
        ((continuous_multiplier _ _ _).comp (continuous_const.prodMk continuous_id))).div
          hs (fun t => Complex.ne_zero_of_re_pos (zero_lt_one.trans (hsr t)))).norm
    obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
      (nonempty_Icc.mpr (by linarith : -T ≤ T)) hg.continuousOn
    change Real.exp (-L * α) * sSup (_ '' Icc (-T) T) ≤ _
    rw [heq]
    exact H α u ha hu t ht
  simp_rw [hd, reciprocalShift, ← hLX]
  calc
    _ ≤ ∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, (K * (L * r) * E α) * B u := by
      have hα : Continuous fun p : ℝ × ℝ => Real.exp (-L * p.1) := by fun_prop
      apply integral₂_mono hη ((hα.continuousOn.mul hBc).mul
        (ratioMaximum_continuous hf hL₀)) ((continuous_const.continuousOn.mul hEc.continuousOn).mul hBc)
      intro p hp
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (Hmax p.1 p.2 hp.1 hp.2) (inv_nonneg.mpr (hB p.2 hp.2).le)
    _ = (K * (L * r)) * (∫ α in (0 : ℝ)..η, E α) * ∫ u in (0 : ℝ)..η, B u := by
      simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
      rw [intervalIntegral.integral_const_mul]
    _ ≤ (K * (L * r)) * (2 / L) * Real.log L := by
      have hBMass : 0 ≤ ∫ u in (0 : ℝ)..η, B u :=
        intervalIntegral.integral_nonneg hη fun u hu => inv_nonneg.mpr (hB u hu).le
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (exponential_mass hL₀) (by positivity))
        (shift_mass hL hη hη') hBMass (by positivity)
    _ = _ := by field_simp

set_option maxHeartbeats 600000 in
/-- The two endpoints use the same frequency. The shared contour bound is the
only conditional premise. -/
theorem stability_conditional (sharedUpper : sharedUpperStatement) : stabilityStatement := by
  let Δ := WidthSpec.delta
  have hΔ : 0 < Δ := by norm_num [Δ, WidthSpec.delta]
  obtain ⟨Cs, Xs, hCs, hXs, Hs⟩ := sharedUpper Δ hΔ le_rfl
  obtain ⟨Cc, Xc, hCc, hXc, Hc⟩ := LocalUniformity.CommonIntegral.common_integral Δ hΔ le_rfl
  obtain ⟨_, Y, _, _, HS⟩ := LocalUniformity.LongConvolution.smoothAbsolute
  obtain ⟨Xb, Hb⟩ := eventually_atTop.mp (large_scales (Y := Y) hΔ (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨Xi, Hi⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (Real.exp 1)))
  obtain ⟨Ci, hCi, interior⟩ := LocalUniformity.MaxKernel.interior
  obtain ⟨Cb, hCb, boundary⟩ := LocalUniformity.MaxKernel.boundary
  let D := Ci + Cb
  let M := 1 + Real.exp 1 + Real.exp 2 + Real.exp 3
  let K := 2 * D + 8 + 16 * M
  have hD : 0 < D := by dsimp [D]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  let X₀ := max 2 (max Xs (max Xc (max Xb Xi)))
  refine ⟨2 * Cs * K + 4608 * Cc, X₀, by dsimp [K]; positivity, le_max_left _ _, ?_⟩
  intro X hX f hf hm h1 β hβ w hw hw'
  let L := Real.log X
  let y := splitPoint Δ X w
  let η := shiftLimit y
  let T := truncationHeight X
  let ρ := scale L w
  let r := ρ ^ (1 / 4 : ℝ)
  let V := multiplier L w β
  let z := X / w
  have hX₂ : 2 ≤ X := (le_max_left _ _).trans hX
  have hX₀ : 0 < X := by linarith
  have hXX := hX
  simp only [X₀, max_le_iff] at hXX
  rcases hXX with ⟨_, hXXs, hXXc, hXXb, hXXi⟩
  have hL : 2 ≤ L := (le_max_left _ _).trans (Hi X hXXi)
  have hL₀ : 0 < L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      ((le_max_right _ _).trans (Hi X hXXi))
  have hlog3L : Real.log L ≤ Real.log (3 * L) :=
    Real.log_le_log hL₀ (by linarith)
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hz₀ : 0 < z := by dsimp [z]; positivity
  have hwA : Admissible L w := ⟨hw, by simpa only [Real.rpow_def_of_pos hX₀, L, div_eq_mul_inv, one_mul] using hw'⟩
  obtain ⟨_, hscales⟩ := Hb X hXXb
  obtain ⟨hyY, hylog, _, _, _, _, _, hT, _, _, _, hη, hη', _⟩ :=
    hscales w X hw hw' (Or.inl rfl)
  have hwlog₀ : 0 ≤ Real.log w := Real.log_nonneg hw
  have hwlog : Real.log w ≤ L / 3 := by
    simpa only [Real.log_exp] using Real.log_le_log hw₀ hwA.2
  have hηw : η * Real.log w ≤ 1 := by
    dsimp [η, shiftLimit]
    rw [one_div_mul_eq_div, div_le_one (by linarith : 0 < Real.log y)]
    exact Real.log_le_log hw₀ (le_max_left _ _)
  have hρ₀ : 0 < ρ := by
    dsimp [ρ, scale]
    exact div_pos (by linarith) hL₀
  have hρ₁ : 1 ≤ L * ρ := by
    dsimp [ρ, scale]
    rw [mul_div_cancel₀ _ hL₀.ne']
    linarith
  have hρ₄ : ρ ≤ 4 := by
    dsimp [ρ, scale]
    rw [div_le_iff₀ hL₀]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 3 * L by positivity)]
  have hr₀ : 0 < r := Real.rpow_pos_of_pos hρ₀ _
  have ⟨hr, hρr⟩ : 1 ≤ L * r ∧ ρ ≤ 4 * r := by
    by_cases hρ : ρ ≤ 1
    · have hh : ρ ≤ r := by
        conv_lhs => rw [← Real.rpow_one ρ]
        exact Real.rpow_le_rpow_of_exponent_ge hρ₀ hρ (by norm_num)
      exact ⟨hρ₁.trans (mul_le_mul_of_nonneg_left hh hL₀.le), by linarith⟩
    · have hh : 1 ≤ r := Real.one_le_rpow (le_of_not_ge hρ) (by norm_num)
      exact ⟨(by linarith : (1 : ℝ) ≤ L).trans (by simpa using mul_le_mul_of_nonneg_left hh hL₀.le),
        by linarith⟩
  have hlogwr : Real.log w ≤ 4 * (L * r) := by
    have hh := mul_le_mul_of_nonneg_left hρr hL₀.le
    have hh' : L * ρ = Real.log w + Real.log (3 * L) := by
      dsimp [ρ, scale]; field_simp
    rw [hh'] at hh
    linarith
  have hyr : Real.log y / L ≤ 2304 * r := by
    have hρL : ρ * L = Real.log w + Real.log (3 * L) := by
      dsimp [ρ, scale]; field_simp
    have he : 6 / WidthSpec.rho0 Δ = (576 : ℝ) := by
      norm_num [Δ, WidthSpec.delta, WidthSpec.rho0, min_def]
    have hy' : Real.log y ≤ 576 * (ρ * L) := by
      dsimp [y, splitPoint]
      rw [he, hρL]
      rcases le_total w (L ^ (576 : ℝ)) with hh | hh
      · rw [max_eq_right hh, Real.log_rpow hL₀]
        nlinarith
      · rw [max_eq_left hh]
        nlinarith
    apply (div_le_iff₀ hL₀).mpr
    have h := mul_le_mul_of_nonneg_right hρr hL₀.le
    nlinarith
  have hCD : Cb ≤ D := by change Cb ≤ Ci + Cb; linarith
  have hID : Ci ≤ D := by change Ci ≤ Ci + Cb; linarith
  have hC : 1 < integrationLine X := abscissa_gt hL₀
  have hpos : 0 < integrationLine X - 2 * η := by linarith
  have hS : LSeriesSummable (smoothPart f y) ((integrationLine X - 2 * η : ℝ) : ℂ) :=
    (HS y hyY f hf _ (by rw [Complex.ofReal_re]; linarith)).1.of_norm
  have hR : LSeriesSummable (roughPart f y) (integrationLine X : ℂ) :=
    summable_rough f hf y _ (by simpa)
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have Hpoint (α u : ℝ) (ha : α ∈ Icc 0 η) (hu : u ∈ Icc 0 η) (t : ℝ) :
      let s := vertical (abscissa L + u) t
      Real.exp (-L * α) * ‖EulerSpec.dirichletSeries f s * V ((α, u), t) / s‖ ≤
        K * (L * r) * Real.exp (-(L / 2) * α) := by
    let s := vertical (abscissa L + u) t
    have HI (ht : |t| ≤ L / 2) : ‖difference f L w β u t‖ ≤ D * (L * r + u) := by
      rcases hu.1.eq_or_lt with h | h
      · rw [← h, add_zero]
        calc
          _ ≤ Cb * L * r := boundary f L w β t hf hm h1 hL hwA hβ (by linarith)
          _ = Cb * (L * r) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hCD (zero_le_one.trans hr)
      · exact (interior f L w β u t hf hm h1 hL hwA hβ h ht).trans
          (mul_le_mul_of_nonneg_right hID (by linarith [hu.1]))
    have HE (ht : L / 2 < |t|) : ‖difference f L w β u t / s‖ ≤ 8 := by
      have hs : |t| ≤ ‖s‖ := by simpa [s, vertical_im] using Complex.abs_im_le_norm s
      rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖s‖)]
      exact (norm_difference_le hf hL hw hu.1).trans (by linarith)
    have hb := ratio_bound hL hwA hη' ha hu hηw hr hf hD (by norm_num : (0 : ℝ) < 8) HI HE
    have hB : (1 / L + u)⁻¹ ≤ L := by
      have hh := inv_anti₀ (show 0 < 1 / L by positivity)
        (le_add_of_nonneg_right hu.1)
      simpa only [one_div, inv_inv] using hh
    -- Half the exponential damping absorbs the factor linear in α.
    let a := L / 2 * α
    have ha₀ : 0 ≤ a := mul_nonneg (by positivity) ha.1
    have he₀ : 1 ≤ Real.exp a := Real.one_le_exp_iff.mpr ha₀
    have he₁ : α * (1 / L + u)⁻¹ + 2 ≤ 2 * Real.exp a := by
      have hh := mul_le_mul_of_nonneg_left hB ha.1
      have h := Real.add_one_le_exp a
      dsimp [a] at h
      linarith
    have herr : (2 * M) * (α * (1 / L + u)⁻¹ + 2) * Real.log w ≤
        (16 * M) * (L * r) * Real.exp a := by
      calc
        _ ≤ (2 * M) * (2 * Real.exp a) * (4 * (L * r)) := by gcongr
        _ = _ := by ring
    have hbase : (2 * D + 8) * (L * r) ≤ (2 * D + 8) * (L * r) * Real.exp a :=
      le_mul_of_one_le_right (by positivity) he₀
    have hsum : ‖EulerSpec.dirichletSeries f s * V ((α, u), t) / s‖ ≤ K * (L * r) * Real.exp a := by
      exact hb.trans (by dsimp [K]; linarith only [hbase, herr])
    calc
      _ ≤ Real.exp (-L * α) * (K * (L * r) * Real.exp a) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        dsimp [a]
        ring
  have huv := Hs X w hXXs hw hw' f hf hm h1 V (continuous_multiplier _ _ _).continuousOn
  have hint := integrate_maximum hf hX₀ (rfl : L = Real.log X) hL
    hη.le hη' hT₀ (by dsimp [K]; positivity) hr₀.le (fun α u ha hu t _ => Hpoint α u ha hu t)
  have hbound : ‖multiplierIntegral f X y V‖ ≤ Cs * (2 * K * r * Real.log L) :=
    huv.trans (mul_le_mul_of_nonneg_left hint hCs.le)
  have hdif := contour_difference hX₀ hw₀ hη.le hT₀ hS hR hpos (β := β)
  have hctr : ‖positivePower X (vertical (-1) (-β)) * verticalIntegral f X y X -
      positivePower z (vertical (-1) (-β)) * verticalIntegral f X y z‖ ≤
      Cs * (2 * K * r * Real.log L) := by
    have hphase : ‖phase X β‖ = 1 := by
      unfold phase
      rw [norm_positivePower, vertical_re, mul_zero, Real.exp_zero]
    calc
      _ = ‖phase X β * multiplierIntegral f X y V‖ := congrArg norm hdif
      _ = ‖multiplierIntegral f X y V‖ := by rw [norm_mul, hphase, one_mul]
      _ ≤ _ := hbound
  have herror (v : ℝ) (hv : 0 < v) (hv' : v = X ∨ v = X / w) :
      ‖normalizedSum f v β - positivePower v (vertical (-1) (-β)) * verticalIntegral f X y v‖
        ≤ Cc * (Real.log y / L) := by
    unfold normalizedSum
    rw [← mul_sub, norm_mul, norm_normalization hv]
    calc
      _ ≤ v⁻¹ * (Cc * (v * Real.log y / L)) :=
        mul_le_mul_of_nonneg_left (Hc X w hXXc hw hw' f hf hm h1 v hv').1 (inv_nonneg.mpr hv.le)
      _ = _ := by
        calc
          _ = (v⁻¹ * v) * (Cc * (Real.log y / L)) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hv.ne', one_mul]
  let A := positivePower X (vertical (-1) (-β)) * verticalIntegral f X y X
  let B := positivePower z (vertical (-1) (-β)) * verticalIntegral f X y z
  change ‖normalizedSum f X β - normalizedSum f z β‖ ≤ _
  rw [show normalizedSum f X β - normalizedSum f z β =
    (normalizedSum f X β - A) + (A - B) - (normalizedSum f z β - B) by ring]
  have hb := ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add (herror X hX₀ (Or.inl rfl)) hctr) (herror z hz₀ (Or.inr rfl)))
  refine hb.trans ?_
  change _ ≤ (2 * Cs * K + 4608 * Cc) * r * Real.log L
  have hh := mul_le_mul_of_nonneg_left hyr hCc.le
  have hh' := mul_le_mul_of_nonneg_left hlogL (show 0 ≤ 2304 * Cc * r by positivity)
  linarith only [hh, hh']

end

end LocalUniformity.Gstable

theorem _root_.«LocalUniformity».«Gstable».«stability» : _root_.«LocalUniformity».«GstableSpec».«stabilityStatement» :=
  @_root_.«LocalUniformity».«Gstable».«stability_conditional» (@_root_.«LocalUniformity».«Ghal».«shared_upper»)
