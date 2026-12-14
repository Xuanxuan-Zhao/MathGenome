import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZGamma
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ginv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Filter Set MeasureTheory
open scoped ContDiff Interval
open scoped BigOperators Topology

namespace LocalUniformity.ZGamma

noncomputable section

open ZGammaSpec

theorem gammaProductLimit : gammaProductLimitStatement := by
  intro z _
  exact Complex.GammaSeq_tendsto_Gamma z

theorem reciprocalGammaEntire : reciprocalGammaEntireStatement := by
  refine ⟨Complex.differentiable_one_div_Gamma, ?_⟩
  intro z
  rw [inv_eq_zero, Complex.Gamma_eq_zero_iff]

def reflectionFactor : reflectionFactorType := ZGammaSpec.reflectionFactor

def sharp : sharpType := ZGammaSpec.sharp

private theorem gamma_norm_le_realGamma {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  dsimp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx']
  simp [Complex.norm_exp]

private theorem gamma_bounded_positive_strip (a b : ℝ) (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖Complex.Gamma z‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    ((Real.differentiableOn_Gamma_Ioi.continuousOn).mono
      (show Icc a b ⊆ Ioi 0 from fun _ hx => ha.trans_le hx.1))
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro z hza hzb
  exact (gamma_norm_le_realGamma (ha.trans_le hza)).trans
    ((hM ⟨z.re, ⟨hza, hzb⟩, rfl⟩).trans (le_max_right _ _))

private theorem reciprocalGamma_norm_shift {z : ℂ} (hz : 1 ≤ |z.im|) (n : ℕ) :
    ‖(Complex.Gamma (z + n))⁻¹‖ ≤ ‖(Complex.Gamma z)⁻¹‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    apply le_trans _ ih
    conv_rhs => rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z + n)]
    rw [norm_mul]
    have hn : 1 ≤ ‖z + (n : ℂ)‖ := by
      apply hz.trans
      simpa using Complex.abs_im_le_norm (z + (n : ℂ))
    nlinarith [norm_nonneg (Complex.Gamma (z + (n : ℂ) + 1))⁻¹]

private theorem reciprocalGamma_reflection_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    (Complex.Gamma z)⁻¹ = Complex.Gamma (1 - z) * Complex.sin (↑Real.pi * z) / ↑Real.pi := by
  have hp : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : Complex.sin (↑Real.pi * z) ≠ 0 := by
    intro he
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp he
    have hi := congrArg Complex.im hn
    simp [Complex.mul_im] at hi
    exact hz hi
  have hg : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero (fun n hn => hz (by
    simpa using congrArg Complex.im hn))
  have hr := Complex.Gamma_mul_Gamma_one_sub z
  apply (eq_div_iff hp).2
  calc
    (Complex.Gamma z)⁻¹ * (↑Real.pi : ℂ) =
        (Complex.Gamma z)⁻¹ * (Complex.Gamma z * Complex.Gamma (1 - z) *
          Complex.sin (↑Real.pi * z)) := by rw [hr, div_mul_cancel₀ _ hs]
    _ = _ := by rw [← mul_assoc (Complex.Gamma z)⁻¹, inv_mul_cancel_left₀ hg]

private theorem complex_sin_norm_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simpa [Complex.mul_re] using le_abs_self z.im)
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simpa [Complex.mul_re] using neg_le_abs z.im)
  have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_mul, Complex.norm_I, mul_one, hn, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact (norm_sub_le _ _).trans (by linarith)

theorem reciprocalGammaGrowth : reciprocalGammaGrowthStatement := by
  intro a b
  obtain ⟨n, hn⟩ := exists_nat_gt b
  obtain ⟨M, hM, hΓ⟩ := gamma_bounded_positive_strip (1 + n - b) (1 + n - a)
    (by linarith)
  let L : ℝ := max 1 (M / Real.pi)
  have hL : 1 ≤ L := le_max_left _ _
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hg (z : ℂ) (haz : a ≤ z.re) (hzb : z.re ≤ b) (ht : 1 ≤ |z.im|) :
      ‖(Complex.Gamma z)⁻¹‖ ≤ L * Real.exp (Real.pi * |z.im|) := by
    let w := z - (n : ℂ)
    have hwim : w.im = z.im := by simp [w]
    have hw : w + (n : ℂ) = z := sub_add_cancel _ _
    conv_lhs => rw [← hw]
    apply (reciprocalGamma_norm_shift (by simpa [hwim] using ht) n).trans
    have hnz : w.im ≠ 0 := by
      intro h
      rw [hwim] at h
      rw [h, abs_zero] at ht
      linarith
    rw [reciprocalGamma_reflection_of_im_ne_zero hnz, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have h1 := hΓ (1 - w) (by simp [w]; linarith) (by simp [w]; linarith)
    have h2 := complex_sin_norm_le ((Real.pi : ℂ) * w)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      abs_mul, abs_of_pos Real.pi_pos, hwim] at h2
    calc
      _ ≤ M * Real.exp (Real.pi * |z.im|) / Real.pi :=
        div_le_div_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) hM.le) Real.pi_pos.le
      _ = (M / Real.pi) * Real.exp (Real.pi * |z.im|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (show M / Real.pi ≤ L from le_max_right _ _) (Real.exp_pos _).le
  let T := Complex.reProdIm (Icc a b) (Icc (-1 : ℝ) 1)
  have hT : IsCompact T := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨P, hP⟩ := hT.bddAbove_image
    (Complex.differentiable_one_div_Gamma.continuous.norm.continuousOn)
  let C := 1 + max 0 (Real.log (max 1 P)) + Real.log L + Real.pi / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro z haz hzb
  have hlog : Real.log 2 ≤ Real.log (2 + |z.im|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg z.im])
  have hx : 0 ≤ |z.im| * Real.log (2 + |z.im|) :=
    mul_nonneg (abs_nonneg _) (hlog2.le.trans hlog)
  by_cases ht : 1 ≤ |z.im|
  · refine (hg z haz hzb ht).trans ?_
    rw [← Real.exp_log hLpos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlin : Real.pi * |z.im| ≤ (Real.pi / Real.log 2) *
        (|z.im| * Real.log (2 + |z.im|)) := by
      calc
        _ = (Real.pi / Real.log 2) * (|z.im| * Real.log 2) := by
          field_simp
        _ ≤ _ := by gcongr
    have hC₁ : Real.log L ≤ C := by
      dsimp [C]
      linarith [le_max_left (0 : ℝ) (Real.log (max 1 P)),
        div_nonneg Real.pi_pos.le hlog2.le]
    have hC₂ : Real.pi / Real.log 2 ≤ C := by
      dsimp [C]
      linarith [le_max_left (0 : ℝ) (Real.log (max 1 P))]
    nlinarith [mul_le_mul_of_nonneg_right hC₂ hx]
  · have hzT : z ∈ T := ⟨⟨haz, hzb⟩, abs_le.mp (le_of_lt (lt_of_not_ge ht))⟩
    have hsmall := hP (mem_image_of_mem _ hzT)
    apply hsmall.trans ((le_max_right (1 : ℝ) P).trans _)
    rw [← Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    apply Real.exp_le_exp.mpr
    have : Real.log (max 1 P) ≤ C := by
      dsimp [C]
      linarith [le_max_right (0 : ℝ) (Real.log (max 1 P)), div_nonneg Real.pi_pos.le hlog2.le]
    nlinarith [mul_nonneg hC.le hx]

private def logHeight (t x : ℝ) : ℝ := Real.log (x ^ 2 + t ^ 2) / 2

private def logHeightSlope (t x : ℝ) : ℝ := x / (x ^ 2 + t ^ 2)

private theorem height_pos {t : ℝ} (ht : 1 ≤ |t|) (x : ℝ) :
    0 < x ^ 2 + t ^ 2 := by
  have h := sq_abs t
  nlinarith [sq_nonneg x, sq_nonneg (|t| - 1)]

private theorem logHeight_deriv {t : ℝ} (ht : 1 ≤ |t|) (x : ℝ) :
    HasDerivAt (logHeight t) (logHeightSlope t x) x := by
  have h := ((((hasDerivAt_id x).pow 2).add_const (t ^ 2)).log (height_pos ht x).ne').div_const 2
  unfold logHeight logHeightSlope
  convert h using 1
  · rfl
  change x / (x ^ 2 + t ^ 2) = ((2 : ℝ) * x ^ (2 - 1 : ℕ) * 1 / (x ^ 2 + t ^ 2)) / 2
  norm_num
  ring

private theorem logHeightSlope_abs {t : ℝ} (ht : 1 ≤ |t|) (x : ℝ) :
    |logHeightSlope t x| ≤ 1 := by
  rw [logHeightSlope, abs_div, abs_of_pos (height_pos ht x), div_le_one (height_pos ht x)]
  nlinarith [sq_abs x, sq_abs t, sq_nonneg (|x| - 1), sq_nonneg (|t| - 1)]

private theorem logHeightSlope_deriv {t : ℝ} (ht : 1 ≤ |t|) (x : ℝ) :
    HasDerivAt (logHeightSlope t) ((t ^ 2 - x ^ 2) / (x ^ 2 + t ^ 2) ^ 2) x := by
  unfold logHeightSlope
  change HasDerivAt (id / (fun y : ℝ => y ^ 2 + t ^ 2)) _ x
  convert (hasDerivAt_id x).div (((hasDerivAt_id x).pow 2).add_const (t ^ 2))
    (height_pos ht x).ne' using 1
  · rfl
  change (t ^ 2 - x ^ 2) / (x ^ 2 + t ^ 2) ^ 2 =
    (1 * (x ^ 2 + t ^ 2) - x * ((2 : ℝ) * x ^ (2 - 1 : ℕ) * 1)) / (x ^ 2 + t ^ 2) ^ 2
  norm_num
  ring

private theorem logHeightSlope_deriv_bound {t x d : ℝ} (ht : 1 ≤ |t|)
    (hd : 0 < d) (hx : d ≤ x) :
    |(t ^ 2 - x ^ 2) / (x ^ 2 + t ^ 2) ^ 2| ≤ 1 / d ^ 2 := by
  have h := height_pos ht x
  rw [abs_div, abs_of_pos (pow_pos h 2)]
  have hnum : |t ^ 2 - x ^ 2| ≤ x ^ 2 + t ^ 2 := by
    exact abs_le.mpr ⟨by linarith [sq_nonneg t], by linarith [sq_nonneg x]⟩
  calc
    _ ≤ (x ^ 2 + t ^ 2) / (x ^ 2 + t ^ 2) ^ 2 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (x ^ 2 + t ^ 2) := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by nlinarith)

private theorem logHeightSlope_sub_bound {t x y d : ℝ} (ht : 1 ≤ |t|)
    (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    |logHeightSlope t x - logHeightSlope t y| ≤ (1 / d ^ 2) * |x - y| := by
  have aux (u v : ℝ) (hu : d ≤ u) (huv : u ≤ v) :
      |logHeightSlope t v - logHeightSlope t u| ≤ (1 / d ^ 2) * (v - u) := by
    simpa only [Real.norm_eq_abs] using
      (norm_image_sub_le_of_norm_deriv_le_segment'
        (fun z _ => (logHeightSlope_deriv ht z).hasDerivWithinAt)
        (fun z hz => by
          rw [Real.norm_eq_abs]
          exact logHeightSlope_deriv_bound ht hd (hu.trans hz.1))
        v ⟨huv, le_rfl⟩)
  rcases le_total y x with h | h
  · simpa [abs_of_nonneg (sub_nonneg.mpr h)] using aux y x hy h
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h),
      abs_sub_comm (logHeightSlope t x) (logHeightSlope t y)]
    exact aux x y hx h

private theorem logHeight_slope_step {t : ℝ} (ht : 1 ≤ |t|) (j : ℕ) :
    ∃ y ∈ Ioo (j : ℝ) (j + 1),
      logHeightSlope t y = logHeight t (j + 1) - logHeight t j := by
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope (f := logHeight t)
    (show (j : ℝ) < j + 1 by linarith)
    (fun x _ => (logHeight_deriv ht x).continuousAt.continuousWithinAt)
    (fun x _ => (logHeight_deriv ht x).differentiableAt.differentiableWithinAt)
  refine ⟨y, hy, ?_⟩
  rwa [(logHeight_deriv ht y).deriv, add_sub_cancel_left, div_one] at he

/-- The logarithmic slope sum differs from the telescoping logarithms by a summable error. -/
private theorem gammaSlopeSum_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t a : ℝ), 1 ≤ |t| → |a| ≤ R → ∀ n : ℕ,
      |(∑ j ∈ Finset.range n, logHeightSlope t (a + j)) -
        (logHeight t n - logHeight t 0)| ≤ B := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R + 1)
  let e : ℕ → ℝ := fun j => if j < N then 2 else 4 * (R + 1) * (1 / (j : ℝ) ^ 2)
  have he0 (j : ℕ) : 0 ≤ e j := by dsimp [e]; split <;> positivity
  have hes : Summable e := by
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left (4 * (R + 1))
    apply h.congr_atTop
    filter_upwards [eventually_ge_atTop N] with j hj
    simp [e, not_lt_of_ge hj]
  refine ⟨∑' j, e j, tsum_nonneg he0, ?_⟩
  intro t a ht ha n
  have htel : ∀ m : ℕ,
      (∑ j ∈ Finset.range m, (logHeight t ((j : ℝ) + 1) - logHeight t j)) =
        logHeight t m - logHeight t 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  rw [← htel, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum fun j _ => ?_).trans (hes.sum_le_tsum _ fun j _ => he0 j))
  obtain ⟨y, hy, hy'⟩ := logHeight_slope_step ht j
  rw [← hy']
  by_cases hj : j < N
  · simpa [e, hj] using
      (abs_sub_le (logHeightSlope t (a + j)) 0 (logHeightSlope t y)).trans
        (by simpa [show (1 : ℝ) + 1 = 2 by norm_num] using add_le_add (logHeightSlope_abs ht (a + j)) (logHeightSlope_abs ht y))
  · have hj' : (N : ℝ) ≤ j := by exact_mod_cast (Nat.le_of_not_gt hj)
    have hjpos : (0 : ℝ) < j := by linarith
    have hlow : (j : ℝ) / 2 ≤ a + j := by linarith [(abs_le.mp ha).1]
    have hyd : |a + (j : ℝ) - y| ≤ R + 1 := by
      have hya := hy.1
      have hyb := hy.2
      exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩
    simp [e, hj]
    refine (logHeightSlope_sub_bound ht (show 0 < (j : ℝ) / 2 by positivity) hlow
      (by linarith [hy.1])).trans ?_
    calc
      _ ≤ (1 / ((j : ℝ) / 2) ^ 2) * (R + 1) := by gcongr
      _ = _ := by ring

private theorem logHeight_eq_log_norm (t x : ℝ) :
    logHeight t x = Real.log ‖(x : ℂ) + (t : ℂ) * Complex.I‖ := by
  have h : ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im, pow_two]
  rw [logHeight, ← h, Real.log_pow]
  ring

private theorem logHeight_zero (t : ℝ) :
    logHeight t 0 = Real.log |t| := by
  rw [logHeight_eq_log_norm]
  simp [Real.norm_eq_abs]

private theorem logHeight_nat_bound {t : ℝ} (ht : 1 ≤ |t|) {n : ℕ} (hn : |t| ≤ n) :
    |logHeight t (n + 1) - Real.log n| ≤ Real.log 3 := by
  have hn1 : (1 : ℝ) ≤ n := ht.trans hn
  have hnp : 0 < (n : ℝ) := by linarith
  have hlo : (n : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 2 + t ^ 2 := by nlinarith
  have hhi : (n + 1 : ℝ) ^ 2 + t ^ 2 ≤ (3 * n : ℝ) ^ 2 := by
    nlinarith [sq_abs t, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (n : ℝ) + |t| by positivity),
      mul_nonneg (sub_nonneg.mpr hn1) (show 0 ≤ (n : ℝ) by positivity)]
  have hl := Real.log_le_log (pow_pos hnp 2) hlo
  have hu := Real.log_le_log (height_pos ht (n + 1)) hhi
  rw [Real.log_pow] at hl
  rw [Real.log_pow, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hnp.ne'] at hu
  norm_num at hl hu
  unfold logHeight
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.log ((n + 1 : ℝ) ^ 2 + t ^ 2) / 2 - Real.log n)]
  linarith

private theorem logHeight_zero_bound {t : ℝ} (ht : 1 ≤ |t|) :
    |logHeight t 0 - Real.log (1 + |t|)| ≤ Real.log 2 := by
  rw [logHeight_zero t, abs_sub_comm]
  have ht' : 0 < |t| := by linarith
  have hl := Real.log_le_log ht' (show |t| ≤ 1 + |t| by linarith)
  have hu := Real.log_le_log (show 0 < 1 + |t| by positivity)
    (show 1 + |t| ≤ 2 * |t| by linarith)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ht'.ne'] at hu
  rwa [abs_of_nonneg (sub_nonneg.mpr hl), sub_le_iff_le_add]

/-- The logarithm of the Euler approximation, with its factorial and height terms removed. -/
private def centeredLogProduct (t : ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  a * (Real.log n - Real.log (1 + |t|)) -
    ∑ j ∈ Finset.range (n + 1), logHeight t (a + j)

private theorem centeredLogProduct_deriv {t : ℝ} (ht : 1 ≤ |t|) (n : ℕ) (a : ℝ) :
    HasDerivAt (centeredLogProduct t n)
      (Real.log n - Real.log (1 + |t|) -
        ∑ j ∈ Finset.range (n + 1), logHeightSlope t (a + j)) a := by
  unfold centeredLogProduct
  have hs := HasDerivAt.fun_sum (u := Finset.range (n + 1)) (fun j _ =>
    (logHeight_deriv ht (a + (j : ℝ))).comp a ((hasDerivAt_id a).add_const (j : ℝ)))
  simpa [Pi.sub_def] using ((hasDerivAt_id a).mul_const (Real.log n - Real.log (1 + |t|))).sub hs

private theorem heightPoint_ne_zero {a t : ℝ} (ht : 1 ≤ |t|) (j : ℕ) :
    (a : ℂ) + (t : ℂ) * Complex.I + (j : ℂ) ≠ 0 := by
  intro h
  have hi : t = 0 := by simpa [Complex.mul_im] using congrArg Complex.im h
  norm_num [hi] at ht

private theorem gamma_height_ne_zero {a t : ℝ} (ht : 1 ≤ |t|) :
    Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro j h
  apply heightPoint_ne_zero (a := a) ht j
  rw [h, neg_add_cancel]

private theorem centeredLogProduct_eq {t : ℝ} (ht : 1 ≤ |t|) {n : ℕ} (hn : 0 < n)
    (a : ℝ) :
    centeredLogProduct t n a =
      Real.log ‖Complex.GammaSeq ((a : ℂ) + (t : ℂ) * Complex.I) n‖ -
      Real.log (n.factorial : ℝ) - a * Real.log (1 + |t|) := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hnorm (j : ℕ) : ‖(a : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (heightPoint_ne_zero ht j)
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have hpow : (0 : ℝ) < (n : ℝ) ^ a := Real.rpow_pos_of_pos hnp _
  rw [centeredLogProduct, Complex.GammaSeq, norm_div, norm_mul, norm_prod]
  have hc : ‖(n : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)‖ = (n : ℝ) ^ a := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnp]
    simp [Complex.mul_re]
  rw [hc, Complex.norm_natCast, Real.log_div (mul_ne_zero hpow.ne' hfac.ne')
    (Finset.prod_ne_zero_iff.mpr (fun j _ => hnorm j)),
    Real.log_mul hpow.ne' hfac.ne', Real.log_rpow hnp, Real.log_prod (fun j _ => hnorm j)]
  have hsum : (∑ j ∈ Finset.range (n + 1), logHeight t (a + j)) =
      ∑ j ∈ Finset.range (n + 1), Real.log ‖(a : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)‖ := by
    apply Finset.sum_congr rfl
    intro j _
    rw [logHeight_eq_log_norm]
    push_cast
    congr 2
    ring
  rw [hsum]
  ring

theorem gammaRatio : gammaRatioStatement := by
  intro R hR
  obtain ⟨B, hB, hsum⟩ := gammaSlopeSum_bound R hR
  let L : ℝ := B + Real.log 3 + Real.log 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let D : ℝ := L * (2 * R)
  have hD : 0 ≤ D := mul_nonneg hL (by positivity)
  refine ⟨Real.exp D, Real.one_le_exp_iff.mpr hD, ?_⟩
  intro a b t ha hb ht
  have hbound (n : ℕ) (hn : |t| ≤ n) (u : ℝ) (hu : |u| ≤ R) :
      |Real.log (n : ℝ) - Real.log (1 + |t|) -
        ∑ j ∈ Finset.range (n + 1), logHeightSlope t (u + j)| ≤ L := by
    have h₁ := hsum t u ht hu (n + 1)
    rw [Nat.cast_succ] at h₁
    have h₂ := logHeight_nat_bound ht hn
    have h₃ := logHeight_zero_bound ht
    apply abs_le.mpr
    dsimp [L]
    constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
      (abs_le.mp h₂).1, (abs_le.mp h₂).2, (abs_le.mp h₃).1, (abs_le.mp h₃).2]
  have hprod (n : ℕ) (hn : |t| ≤ n) :
      |centeredLogProduct t n a - centeredLogProduct t n b| ≤ D := by
    have aux (u v : ℝ) (h : u ≤ v) (hu : |u| ≤ R) (hv : |v| ≤ R) :
        |centeredLogProduct t n v - centeredLogProduct t n u| ≤ D := by
      have hdiff := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun x _ => (centeredLogProduct_deriv ht n x).hasDerivWithinAt)
        (fun x (hx : x ∈ Ico u v) => by
          rw [Real.norm_eq_abs]
          exact hbound n hn x (abs_le.mpr ⟨(abs_le.mp hu).1.trans hx.1,
            hx.2.le.trans (abs_le.mp hv).2⟩))
        v ⟨h, le_rfl⟩
      rw [Real.norm_eq_abs] at hdiff
      exact hdiff.trans (mul_le_mul_of_nonneg_left
        (by linarith [(abs_le.mp hu).1, (abs_le.mp hv).2]) hL)
    rcases le_total b a with h | h
    · exact aux b a h hb ha
    · rw [abs_sub_comm]
      exact aux a b h ha hb
  let z (u : ℝ) : ℂ := (u : ℂ) + (t : ℂ) * Complex.I
  have hz (u : ℝ) : Complex.Gamma (z u) ≠ 0 := gamma_height_ne_zero ht
  have hlim (u : ℝ) := (Complex.GammaSeq_tendsto_Gamma (z u)).norm.log (norm_ne_zero_iff.mpr (hz u))
  have habs := (((hlim a).sub (hlim b)).sub_const ((a - b) * Real.log (1 + |t|))).abs
  have hlog : |(Real.log ‖Complex.Gamma (z a)‖ - Real.log ‖Complex.Gamma (z b)‖) -
      (a - b) * Real.log (1 + |t|)| ≤ D := by
    apply le_of_tendsto habs
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : |t| ≤ n := hN.le.trans (by exact_mod_cast hn)
    have hnpos : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have hp := hprod n hn'
    rw [centeredLogProduct_eq ht hnpos, centeredLogProduct_eq ht hnpos] at hp
    convert hp using 2
    dsimp [z]
    ring
  have hbase : 0 < 1 + |t| := by positivity
  have hratio : 0 < ‖Complex.Gamma (z a) / Complex.Gamma (z b)‖ :=
    norm_pos_iff.mpr (div_ne_zero (hz _) (hz _))
  have hp := Real.rpow_pos_of_pos hbase (a - b)
  have h₁ : 0 < (Real.exp D)⁻¹ * (1 + |t|) ^ (a - b) :=
    mul_pos (inv_pos.mpr (Real.exp_pos _)) hp
  have h₂ : 0 < Real.exp D * (1 + |t|) ^ (a - b) := mul_pos (Real.exp_pos _) hp
  change (Real.exp D)⁻¹ * (1 + |t|) ^ (a - b) ≤
    ‖Complex.Gamma (z a) / Complex.Gamma (z b)‖ ∧
    ‖Complex.Gamma (z a) / Complex.Gamma (z b)‖ ≤ Real.exp D * (1 + |t|) ^ (a - b)
  rw [← Real.log_le_log_iff h₁ hratio, ← Real.log_le_log_iff hratio h₂,
    Real.log_mul (inv_ne_zero (Real.exp_ne_zero _)) hp.ne',
    Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_inv, Real.log_exp,
    Real.log_rpow hbase, norm_div, Real.log_div (norm_ne_zero_iff.mpr (hz _))
      (norm_ne_zero_iff.mpr (hz _))]
  exact ⟨by linarith [(abs_le.mp hlog).1], by linarith [(abs_le.mp hlog).2]⟩

private theorem reflectionFactor_differentiableAt {s : ℂ} (hs : 0 ≤ s.re) :
    DifferentiableAt ℂ ZGammaSpec.reflectionFactor s := by
  have hΓ (a : ℂ) (ha : 0 < a.re) : DifferentiableAt ℂ Complex.Gamma (a + s) :=
    Complex.differentiableAt_Gamma _ (fun n h => by
      have hr := congrArg Complex.re h
      simp at hr
      linarith [Nat.cast_nonneg (α := ℝ) n])
  have h₁ := (hΓ (5 / 6) (by norm_num [Complex.div_re])).comp s
    ((differentiableAt_const (5 / 6 : ℂ)).add differentiableAt_id)
  have h₂ := (hΓ (7 / 6) (by norm_num [Complex.div_re])).comp s
    ((differentiableAt_const (7 / 6 : ℂ)).add differentiableAt_id)
  exact ((h₁.mul h₂).mul (Complex.differentiable_one_div_Gamma.differentiableAt.comp s
    ((differentiableAt_const (5 / 6 : ℂ)).sub differentiableAt_id))).mul
    (Complex.differentiable_one_div_Gamma.differentiableAt.comp s
      ((differentiableAt_const (7 / 6 : ℂ)).sub differentiableAt_id))

private theorem reflectionFactor_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 6 →
      ‖ZGammaSpec.reflectionFactor s‖ ≤ M * (1 + |s.im|) ^ 24 := by
  obtain ⟨C, hC, hratio⟩ := gammaRatio 8 (by norm_num)
  let T := Complex.reProdIm (Icc (0 : ℝ) 6) (Icc (-1 : ℝ) 1)
  have hT : IsCompact T := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B, hB⟩ := hT.bddAbove_image (f := fun s => ‖ZGammaSpec.reflectionFactor s‖)
    (fun s hs => (reflectionFactor_differentiableAt hs.1.1).continuousAt.norm.continuousWithinAt)
  let M := max (C * C) (max 1 B)
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM : 0 < M := zero_lt_one.trans_le hM₁
  refine ⟨M, hM, ?_⟩
  intro s h₀ h₆
  have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  by_cases ht : 1 ≤ |s.im|
  · have aux (a : ℝ) (ha : 0 ≤ a) (ha₂ : a ≤ 2) :
        ‖Complex.Gamma ((a : ℂ) + s) / Complex.Gamma ((a : ℂ) - s)‖ ≤
          C * (1 + |s.im|) ^ (12 : ℕ) := by
      have h₁ : |a + s.re| ≤ 8 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h₂ : |a - s.re| ≤ 8 := abs_le.mpr ⟨by linarith, by linarith⟩
      have u : (a : ℂ) + s = ((a + s.re : ℝ) : ℂ) + (s.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      have v : (a : ℂ) - s =
          starRingEnd ℂ (((a - s.re : ℝ) : ℂ) + (s.im : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      rw [u, v, Complex.Gamma_conj, norm_div, Complex.norm_conj, ← norm_div]
      refine ((hratio _ _ _ h₁ h₂ ht).2).trans ?_
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hbase
      norm_num
      linarith
    have h₁ := aux (5 / 6) (by norm_num) (by norm_num)
    have h₂ := aux (7 / 6) (by norm_num) (by norm_num)
    push_cast at h₁ h₂
    rw [ZGammaSpec.reflectionFactor,
      show ∀ x y u v : ℂ, x * y * u⁻¹ * v⁻¹ = (x / u) * (y / v) by
        intros; simp only [div_eq_mul_inv]; ring, norm_mul]
    calc
      _ ≤ (C * (1 + |s.im|) ^ 12) * (C * (1 + |s.im|) ^ 12) :=
        mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
      _ = (C * C) * (1 + |s.im|) ^ 24 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (show C * C ≤ M from le_max_left _ _) (by positivity)
  · have hs : s ∈ T := ⟨⟨h₀, h₆⟩, abs_le.mp (le_of_lt (lt_of_not_ge ht))⟩
    refine (hB (mem_image_of_mem _ hs)).trans ?_
    calc
      B ≤ M := (le_max_right 1 B).trans (le_max_right _ _)
      _ = M * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hbase) hM.le

private theorem mellinTest_differentiable {V : ℝ → ℂ} (hV : GinvSpec.IsMellinTest V) :
    Differentiable ℂ (GinvSpec.mellinTransform V) := by
  intro s
  obtain ⟨B, hB⟩ := hV.2.1.bddAbove
  obtain ⟨a, ha, hsupp⟩ : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ tsupport V, a ≤ x := by
    by_cases hne : (tsupport V).Nonempty
    · exact ⟨sInf (tsupport V), hV.2.2 (hV.2.1.sInf_mem hne),
        fun x hx => csInf_le hV.2.1.bddBelow hx⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩
  apply mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (hV.1.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi) _ (by linarith) _ (by linarith)
  · apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [eventually_gt_atTop B] with x hx
    rw [show V x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx.not_ge (hB h))]
    simp
  · apply Asymptotics.IsBigO.of_bound 0
    have h : Iio a ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds ha)
    filter_upwards [h] with x hx
    rw [show V x = 0 from image_eq_zero_of_notMem_tsupport (fun h => (not_lt_of_ge (hsupp x h)) hx)]
    simp

private theorem sharpIntegrand_differentiableAt {V : ℝ → ℂ}
    (hV : GinvSpec.IsMellinTest V) {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 ≤ s.re) :
    DifferentiableAt ℂ (sharpIntegrand V x) s := by
  exact ((reflectionFactor_differentiableAt hs).mul
    ((mellinTest_differentiable hV).differentiableAt.comp s differentiableAt_id.neg)).mul
    (differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))

private theorem integrable_heightWeight : Integrable (fun t : ℝ => 1 / (1 + |t|) ^ 2) := by
  simpa [Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1 + |(_ : ℝ)|),
    Real.rpow_natCast, ← one_div] using
    (integrable_one_add_norm (E := ℝ) (r := 2) (by simp))

theorem sharpConvergent : sharpConvergentStatement := by
  intro V hV x hx
  obtain ⟨M, hM, hΓ⟩ := reflectionFactor_bound
  obtain ⟨B, hB, hdecay⟩ := Ginv.mellinRapidDecay V hV (-1) (-1) 26
  change Integrable (fun t : ℝ => sharpIntegrand V x (1 + (t : ℂ) * Complex.I))
  apply (integrable_heightWeight.const_mul (M * B * x ^ (-1 : ℝ))).mono'
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro t
    have hcont : ContinuousAt (fun y : ℝ => 1 + (y : ℂ) * Complex.I) t := by fun_prop
    exact ContinuousAt.comp (f := fun y : ℝ => 1 + (y : ℂ) * Complex.I)
      (sharpIntegrand_differentiableAt hV hx
        (show 0 ≤ (1 + (t : ℂ) * Complex.I).re by simp [Complex.mul_re])).continuousAt hcont
  · filter_upwards with t
    let s : ℂ := 1 + (t : ℂ) * Complex.I
    have hr : s.re = 1 := by simp [s, Complex.mul_re]
    have hi : s.im = t := by simp [s, Complex.mul_im]
    have hg := hΓ s (by rw [hr]; norm_num) (by rw [hr]; norm_num)
    have hm := hdecay (-s) (by simp [hr]) (by simp [hr])
    simp only [Complex.neg_im, abs_neg, hi] at hm
    rw [hi] at hg
    have hk : ‖(x : ℂ) ^ (-s)‖ = x ^ (-1 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re, hr]
    change ‖sharpIntegrand V x s‖ ≤ (M * B * x ^ (-1 : ℝ)) * (1 / (1 + |t|) ^ 2)
    rw [sharpIntegrand, norm_mul, norm_mul, hk]
    calc
      _ ≤ (M * (1 + |t|) ^ 24) * (B / (1 + |t|) ^ 26) * x ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hg hm (norm_nonneg _) (by positivity)) (by positivity)
      _ = _ := by
        have h : 0 < 1 + |t| := by positivity
        field_simp

private theorem mellin_eq_interval_of_support {f : ℝ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hf : tsupport f ⊆ Ioc a b) (s : ℂ) :
    mellin f s = ∫ x in a..b, (x : ℂ) ^ (s - 1) * f x := by
  rw [mellin, intervalIntegral.integral_of_le hab]
  simp only [smul_eq_mul]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun x hx => ha.trans hx.1)
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hf h)), mul_zero]

/-- Integration by parts moves one derivative onto the test and shifts the Mellin argument. -/
private theorem mellin_deriv_step {f : ℝ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hf : tsupport f ⊆ Ioo a b) (hsmooth : ContDiff ℝ 2 f)
    {s : ℂ} (hs : s ≠ 0) :
    mellin (deriv f) (s + 1) = -(s * mellin f s) := by
  have hf' := tsupport_deriv_subset.trans hf
  rw [mellin_eq_interval_of_support ha hab (hf'.trans Ioo_subset_Ioc_self),
    mellin_eq_interval_of_support ha hab (hf.trans Ioo_subset_Ioc_self), add_sub_cancel_right]
  have hder (x : ℝ) (hx : x ∈ [[a, b]]) :
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) [[a, b]] x := by
    rw [uIcc_of_le hab] at hx
    exact (hasDerivAt_ofReal_cpow_const (ha.trans_le hx.1).ne' hs).hasDerivWithinAt
  have hc : ContinuousOn (fun x : ℝ => s * (x : ℂ) ^ (s - 1)) [[a, b]] := by
    apply continuousOn_const.mul
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr (ha.trans_le hx.1))).comp
        Complex.continuous_ofReal.continuousAt |>.continuousWithinAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hder
    (fun x _ => (hsmooth.differentiable (by decide) x).hasDerivAt.hasDerivWithinAt)
    (hc.intervalIntegrable) ((hsmooth.continuous_deriv (by decide)).intervalIntegrable a b)]
  have hfa : f a = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hf h).1)
  have hfb : f b = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hf h).2)
  simp only [hfa, hfb, mul_zero, sub_self, zero_sub, mul_assoc,
    intervalIntegral.integral_const_mul]

private theorem tsupport_iteratedDeriv_le (f : ℝ → ℂ) (j : ℕ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

private theorem mellin_uniform_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : ℝ → ℂ), tsupport f ⊆ Icc a b →
      ∀ K : ℝ, 0 ≤ K → (∀ x, ‖f x‖ ≤ K) → ∀ s : ℂ, -6 ≤ s.re → s.re ≤ 40 →
        ‖mellin f s‖ ≤ B * K := by
  let u := a / 2
  let v := b + 1
  have hu : 0 < u := by dsimp [u]; positivity
  have huv : u ≤ v := by dsimp [u, v]; linarith
  let T := Icc u v ×ˢ Icc (-7 : ℝ) 39
  have hc : ContinuousOn (fun p : ℝ × ℝ => p.1 ^ p.2) T := by
    intro p hp
    exact (Real.continuousAt_rpow_of_ne p (hu.trans_le hp.1.1).ne').continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc) : IsCompact T).bddAbove_image hc
  refine ⟨max 0 M * (v - u), by positivity, ?_⟩
  intro f hf K hK hnorm s hlow hhigh
  have hsub : tsupport f ⊆ Ioc u v := by
    intro x hx
    have h := hf hx
    exact ⟨by dsimp [u]; linarith [h.1], by dsimp [v]; linarith [h.2]⟩
  rw [mellin_eq_interval_of_support hu huv hsub]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := max 0 M * K)
    (fun x hx => ?_)).trans ?_
  · rw [uIoc_of_le huv] at hx
    have hxpos := hu.trans hx.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.sub_re, Complex.one_re]
    have hpair : (x, s.re - 1) ∈ T :=
      ⟨⟨hx.1.le, hx.2⟩, ⟨by linarith, by linarith⟩⟩
    exact mul_le_mul ((hM (mem_image_of_mem _ hpair)).trans (le_max_right _ _))
      (hnorm x) (norm_nonneg _) (by positivity)
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact le_of_eq (by ring)

private theorem mellin_quantitative_decay {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ V : ℝ → ℂ, GinvSpec.IsMellinTest V → tsupport V ⊆ Icc a b →
      ∀ K : ℝ, 0 ≤ K → (∀ j : ℕ, j ≤ 40 → ∀ x, ‖iteratedDeriv j V x‖ ≤ K) →
        ∀ s : ℂ, -6 ≤ s.re → s.re ≤ 0 →
          ‖GinvSpec.mellinTransform V s‖ ≤ B * K / (1 + |s.im|) ^ 40 := by
  obtain ⟨B, hB, hbound⟩ := mellin_uniform_bound ha hab
  refine ⟨2 ^ 40 * B, by positivity, ?_⟩
  intro V hV hsupp K hK hnorm s hlo hhi
  have hsmooth (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j V) := by
    induction j with
    | zero => simpa using hV.1
    | succ j ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
  have hder j : tsupport (iteratedDeriv j V) ⊆ Icc a b :=
    (tsupport_iteratedDeriv_le V j).trans hsupp
  have huniform j (hj : j ≤ 40) : ‖mellin (iteratedDeriv j V) (s + (j : ℂ))‖ ≤ B * K := by
    apply hbound _ (hder j) K hK (hnorm j hj)
    · simp; linarith [Nat.cast_nonneg (α := ℝ) j]
    · have : (j : ℝ) ≤ 40 := by exact_mod_cast hj
      simp; linarith
  have hu0 : ‖mellin V s‖ ≤ B * K := by simpa using huniform 0 (by decide)
  change ‖mellin V s‖ ≤ _
  apply (le_div_iff₀ (by positivity)).2
  by_cases ht : 1 ≤ |s.im|
  · have hstep j : |s.im| * ‖mellin (iteratedDeriv j V) (s + (j : ℂ))‖ ≤
        ‖mellin (iteratedDeriv (j + 1) V) (s + (↑(j + 1) : ℂ))‖ := by
      have hs' : s + (j : ℂ) ≠ 0 := by
        intro he
        have hi := congrArg Complex.im he
        simp at hi
        norm_num [hi] at ht
      have h := mellin_deriv_step (f := iteratedDeriv j V)
        (a := a / 2) (b := b + 1) (by positivity) (by linarith)
        (fun x hx => ⟨by linarith [(hder j hx).1], by linarith [(hder j hx).2]⟩)
        ((hsmooth j).of_le (by simp)) hs'
      rw [← iteratedDeriv_succ, add_assoc, ← Nat.cast_succ] at h
      rw [h, norm_neg, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa using Complex.abs_im_le_norm (s + (j : ℂ))
    have hind (j : ℕ) : |s.im| ^ j * ‖mellin V s‖ ≤
        ‖mellin (iteratedDeriv j V) (s + (j : ℂ))‖ := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, mul_right_comm, mul_comm (|s.im| ^ j * _)]
        exact (mul_le_mul_of_nonneg_left ih (abs_nonneg _)).trans (hstep j)
    have hp : (1 + |s.im|) ^ 40 ≤ (2 * |s.im|) ^ 40 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ ‖mellin V s‖ * (2 * |s.im|) ^ 40 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = 2 ^ 40 * (|s.im| ^ 40 * ‖mellin V s‖) := by rw [mul_pow]; ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hind 40).trans (huniform 40 le_rfl)) (by positivity)
  · have hp := pow_le_pow_left₀ (show 0 ≤ 1 + |s.im| by positivity)
      (show 1 + |s.im| ≤ 2 by linarith) 40
    calc
      _ ≤ (B * K) * 2 ^ 40 := mul_le_mul hu0 hp (by positivity) (by positivity)
      _ = _ := by ring

/-- A rectangle contour shift for holomorphic integrands with integrable uniform decay. -/
private theorem integral_vertical_eq {f : ℂ → ℂ} {a b A : ℝ} (hab : a ≤ b)
    (hf : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ f s)
    (hbound : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ A / (1 + |s.im|) ^ 2)
    (ha : Complex.VerticalIntegrable f a) (hb : Complex.VerticalIntegrable f b) :
    (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * Complex.I) := by
  let H (T : ℝ) := ∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℂ) * Complex.I)
  let J (c T : ℝ) := ∫ y : ℝ in -T..T, f ((c : ℂ) + (y : ℂ) * Complex.I)
  have hrect (T : ℝ) :
      H (-T) - H T + Complex.I * J b T - Complex.I * J a T = 0 := by
    have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ((b : ℂ) + (T : ℂ) * Complex.I) (by
        intro s hs
        have hs' := (Complex.mem_reProdIm.mp hs).1
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
          uIcc_of_le hab] at hs'
        exact (hf s hs'.1 hs'.2).differentiableWithinAt)
    simpa [H, J, Complex.mul_re, Complex.mul_im, smul_eq_mul] using hh
  have hH (T : ℝ) : ‖H T‖ ≤ A / (1 + |T|) ^ 2 * (b - a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    simpa [Complex.mul_re, Complex.mul_im] using hbound
      ((x : ℂ) + (T : ℂ) * Complex.I) (by simpa [Complex.mul_re] using hx.1.le)
        (by simpa [Complex.mul_re] using hx.2)
  have hfall : Tendsto (fun T : ℝ => A / (1 + T) ^ 2 * (b - a)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun T : ℝ => 1 + T) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    have h₂ := (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp h₁
    simpa using (h₂.const_div_atTop A).mul_const (b - a)
  have hHoriz (ε : ℝ) (hε : |ε| = 1) : Tendsto (fun T : ℝ => H (ε * T)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfall
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    simpa only [abs_mul, hε, one_mul, abs_of_nonneg hT] using hH (ε * T)
  have hpos : Tendsto H atTop (𝓝 0) := by simpa using hHoriz 1 (by norm_num)
  have hneg : Tendsto (fun T : ℝ => H (-T)) atTop (𝓝 0) := by
    simpa using hHoriz (-1) (by norm_num)
  have hJa := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hJb := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hneg.sub hpos).add (hJb.const_mul Complex.I)).sub (hJa.const_mul Complex.I)
  have hz : Complex.I * (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    have hzero : Tendsto (fun T : ℝ => H (-T) - H T + Complex.I * J b T - Complex.I * J a T)
        atTop (𝓝 (0 : ℂ)) := tendsto_const_nhds.congr (fun T => (hrect T).symm)
    simpa only [zero_sub, neg_zero, zero_add] using tendsto_nhds_unique hlim hzero
  exact (mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp hz)).symm

private def momentIntegrand (V : ℝ → ℂ) (i : ℕ) (x : ℝ) (s : ℂ) : ℂ :=
  (-s) ^ i * sharpIntegrand V x s

private def sharpMoment (V : ℝ → ℂ) (i : ℕ) (c x : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, momentIntegrand V i x ((c : ℂ) + (t : ℂ) * Complex.I)

private theorem momentIntegrand_differentiableAt {V : ℝ → ℂ}
    (hV : GinvSpec.IsMellinTest V) {x : ℝ} (hx : 0 < x) (i : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    DifferentiableAt ℂ (momentIntegrand V i x) s :=
  (differentiableAt_id.neg.pow i).mul (sharpIntegrand_differentiableAt hV hx hs)

/-- A common integrable majorant on the closed shift strip, including the differentiated integrands. -/
private theorem momentIntegrand_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (V : ℝ → ℂ), GinvSpec.IsMellinTest V → tsupport V ⊆ Icc a b →
    ∀ K : ℝ, 0 ≤ K → (∀ j : ℕ, j ≤ 40 → ∀ x, ‖iteratedDeriv j V x‖ ≤ K) →
    ∀ i : ℕ, i ≤ 7 → ∀ x : ℝ, 0 < x → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 6 →
      ‖momentIntegrand V i x s‖ ≤ A * K * x ^ (-s.re) / (1 + |s.im|) ^ 2 := by
  obtain ⟨M, hM, hg⟩ := reflectionFactor_bound
  obtain ⟨B, hB, hm⟩ := mellin_quantitative_decay ha hab
  refine ⟨6 ^ 7 * M * B, by positivity, ?_⟩
  intro V hV hs K hK hn i hi x hx s h₀ h₆
  let u := 1 + |s.im|
  have hu : 1 ≤ u := by dsimp [u]; linarith [abs_nonneg s.im]
  have hup : 0 < u := zero_lt_one.trans_le hu
  have hΓ : ‖ZGammaSpec.reflectionFactor s‖ ≤ M * u ^ 24 := hg s h₀ h₆
  have hMell : ‖GinvSpec.mellinTransform V (-s)‖ ≤ B * K / u ^ 40 := by
    simpa [u] using hm V hV hs K hK hn (-s)
      (by simpa using neg_le_neg h₆) (by simpa using neg_nonpos.mpr h₀)
  have hnorm : ‖-s‖ ≤ 6 * u := by
    rw [norm_neg]
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_nonneg h₀]
    dsimp [u]
    linarith [abs_nonneg s.im]
  have hpow : ‖-s‖ ^ i ≤ (6 * u) ^ 7 :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm i).trans (pow_le_pow_right₀ (by linarith) hi)
  have hkernel : ‖(x : ℂ) ^ (-s)‖ = x ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re]
  rw [momentIntegrand, sharpIntegrand, norm_mul, norm_mul, norm_mul, norm_pow, hkernel]
  change _ ≤ _ / u ^ 2
  calc
    _ ≤ (6 * u) ^ 7 * (M * u ^ 24 * (B * K / u ^ 40) * x ^ (-s.re)) := by
      gcongr
    _ = (6 ^ 7 * M * B * K * x ^ (-s.re)) / u ^ 9 := by
      rw [mul_pow]; field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_right₀ hu (by decide)

private theorem moment_vertical_bound {V : ℝ → ℂ} {i : ℕ} {x c A : ℝ}
    (hbound : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 6 →
      ‖momentIntegrand V i x s‖ ≤ A * x ^ (-s.re) / (1 + |s.im|) ^ 2)
    (h₀ : 0 ≤ c) (h₆ : c ≤ 6) (t : ℝ) :
    ‖momentIntegrand V i x ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (A * x ^ (-c)) * (1 / (1 + |t|) ^ 2) := by
  simpa [Complex.mul_re, Complex.mul_im, div_eq_mul_inv] using
    hbound ((c : ℂ) + (t : ℂ) * Complex.I)
      (by simpa [Complex.mul_re] using h₀) (by simpa [Complex.mul_re] using h₆)

private theorem moment_vertical_continuous {V : ℝ → ℂ} (hV : GinvSpec.IsMellinTest V)
    {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c) (i : ℕ) :
    Continuous (fun t : ℝ => momentIntegrand V i x ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ContinuousAt.comp (f := fun y : ℝ => (c : ℂ) + (y : ℂ) * Complex.I)
    (momentIntegrand_differentiableAt hV hx i (by simpa [Complex.mul_re] using hc)).continuousAt
    (by fun_prop)

private theorem moment_vertical_integrable {V : ℝ → ℂ} (hV : GinvSpec.IsMellinTest V)
    {i : ℕ} {x c A : ℝ} (hx : 0 < x)
    (hbound : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 6 →
      ‖momentIntegrand V i x s‖ ≤ A * x ^ (-s.re) / (1 + |s.im|) ^ 2)
    (h₀ : 0 ≤ c) (h₆ : c ≤ 6) :
    Complex.VerticalIntegrable (momentIntegrand V i x) c :=
  (integrable_heightWeight.const_mul (A * x ^ (-c))).mono'
    (moment_vertical_continuous hV hx h₀ i).aestronglyMeasurable
    (Eventually.of_forall (moment_vertical_bound hbound h₀ h₆))

private theorem sharpMoment_shift {V : ℝ → ℂ} (hV : GinvSpec.IsMellinTest V)
    {i : ℕ} {x a b A : ℝ} (hx : 0 < x)
    (hbound : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 6 →
      ‖momentIntegrand V i x s‖ ≤ A * x ^ (-s.re) / (1 + |s.im|) ^ 2)
    (hA : 0 ≤ A) (h₀ : 0 ≤ a) (hab : a ≤ b) (h₆ : b ≤ 6) :
    sharpMoment V i a x = sharpMoment V i b x := by
  unfold sharpMoment
  congr 1
  apply integral_vertical_eq (A := A * max 1 (x ^ (-6 : ℝ))) hab
  · exact fun s hsa hsb => momentIntegrand_differentiableAt hV hx i (h₀.trans hsa)
  · intro s hsa hsb
    have hz₀ := h₀.trans hsa
    have hz₆ := hsb.trans h₆
    refine (hbound s hz₀ hz₆).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    apply mul_le_mul_of_nonneg_left _ hA
    by_cases h : 1 ≤ x
    · apply le_trans _ (le_max_left _ _)
      rw [← Real.rpow_zero x]
      exact Real.rpow_le_rpow_of_exponent_le h (by linarith)
    · apply le_trans _ (le_max_right _ _)
      exact Real.rpow_le_rpow_of_exponent_ge hx (le_of_not_ge h) (by linarith)
  · exact moment_vertical_integrable hV hx hbound h₀ (hab.trans h₆)
  · exact moment_vertical_integrable hV hx hbound (h₀.trans hab) h₆

private theorem momentIntegrand_hasDerivAt (V : ℝ → ℂ) (i : ℕ) {x : ℝ} (hx : 0 < x)
    {s : ℂ} (hs : s ≠ 0) :
    HasDerivAt (fun x => momentIntegrand V i x s)
      (x⁻¹ • momentIntegrand V (i + 1) x s) x := by
  let C := ZGammaSpec.reflectionFactor s * GinvSpec.mellinTransform V (-s)
  have h := (hasDerivAt_ofReal_cpow_const hx.ne' (neg_ne_zero.mpr hs)).const_mul ((-s) ^ i * C)
  have he : (-s) ^ i * C * (-s * (x : ℂ) ^ (-s - 1)) =
      x⁻¹ • momentIntegrand V (i + 1) x s := by
    rw [momentIntegrand, sharpIntegrand, pow_succ, Complex.real_smul, Complex.ofReal_inv,
      Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]
    dsimp [C]
    simp only [div_eq_mul_inv]
    ring
  rw [← he]
  convert h using 1
  ext y
  simp only [momentIntegrand, sharpIntegrand, C]
  ring

private theorem sharpMoment_hasDerivAt {V : ℝ → ℂ} (hV : GinvSpec.IsMellinTest V)
    {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ i : ℕ, i ≤ 7 → ∀ x : ℝ, 0 < x → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 6 →
      ‖momentIntegrand V i x s‖ ≤ A * x ^ (-s.re) / (1 + |s.im|) ^ 2)
    {i : ℕ} (hi : i ≤ 6) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (sharpMoment V i 1) (x⁻¹ • sharpMoment V (i + 1) 1 x) x := by
  let s (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I
  have hz (t : ℝ) : s t ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num [s, Complex.mul_re] at hr
  let l := x / 2
  have hl : 0 < l := by dsimp [l]; positivity
  have hlx : l < x := by dsimp [l]; linarith
  let F (y t : ℝ) := momentIntegrand V i y (s t)
  let F' (y t : ℝ) := y⁻¹ • momentIntegrand V (i + 1) y (s t)
  have hf : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) volume := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (moment_vertical_continuous hV hy (by norm_num : (0 : ℝ) ≤ 1) i).aestronglyMeasurable
  have hfi : Integrable (F x) := moment_vertical_integrable hV hx
    (hbound i (by omega) x hx) (by norm_num) (by norm_num)
  have hf' : AEStronglyMeasurable (F' x) volume :=
    (moment_vertical_continuous hV hx (by norm_num : (0 : ℝ) ≤ 1) (i + 1)).aestronglyMeasurable.const_smul x⁻¹
  have hder : ∀ᵐ t : ℝ, ∀ y ∈ Ioi l, HasDerivAt (F · t) (F' y t) y :=
    Eventually.of_forall (fun t y hy => momentIntegrand_hasDerivAt V i (hl.trans hy) (hz t))
  have hdom : ∀ᵐ t : ℝ, ∀ y ∈ Ioi l,
      ‖F' y t‖ ≤ (A * l⁻¹ * l⁻¹) * (1 / (1 + |t|) ^ 2) := by
    filter_upwards with t y hy
    have hy₀ := hl.trans hy
    have hle : y⁻¹ ≤ l⁻¹ := inv_anti₀ hl hy.le
    have h := moment_vertical_bound (hbound (i + 1) (by omega) y hy₀)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) t
    rw [Real.rpow_neg_one] at h
    change ‖y⁻¹ • momentIntegrand V (i + 1) y (s t)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ y⁻¹)]
    calc
      _ ≤ y⁻¹ * ((A * y⁻¹) * (1 / (1 + |t|) ^ 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ l⁻¹ * ((A * l⁻¹) * (1 / (1 + |t|) ^ 2)) := by gcongr
      _ = _ := by ring
  have hint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds hlx)
    hf hfi hf' hdom (integrable_heightWeight.const_mul _) hder).2
  have hscaled := hint.const_smul (1 / (2 * Real.pi) : ℝ)
  convert hscaled using 1
  · rfl
  · simp only [sharpMoment, F', s, Complex.ofReal_one, MeasureTheory.integral_smul, smul_comm x⁻¹]

private theorem sharp_eq_moment_zero (V : ℝ → ℂ) : ZGammaSpec.sharp V = sharpMoment V 0 1 := by
  ext x
  simp [ZGammaSpec.sharp, sharpMoment, momentIntegrand]

theorem sharpEstimate : sharpEstimateStatement := by
  intro a b ha hab
  obtain ⟨A, hA, hdom⟩ := momentIntegrand_bound ha hab
  let D : ℝ := (1 / (2 * Real.pi)) * (∫ t : ℝ, 1 / (1 + |t|) ^ 2) * A
  have hD : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg (mul_nonneg (by positivity) (integral_nonneg (fun t => by positivity))) hA
  refine ⟨64 * (1 + D), by positivity, ?_⟩
  intro V hV hs K hK hnorm
  have hbound (i : ℕ) (hi : i ≤ 7) (x : ℝ) (hx : 0 < x) :=
    hdom V hV hs K hK hnorm i hi x hx
  have hder (i : ℕ) (hi : i ≤ 6) (x : ℝ) (hx : 0 < x) :=
    sharpMoment_hasDerivAt hV (mul_nonneg hA hK) hbound hi hx
  have hcont (n : ℕ) : ∀ i : ℕ, n + i ≤ 6 →
      ContDiffOn ℝ (n : ℕ∞ω) (sharpMoment V i 1) (Ioi 0) := by
    induction n with
    | zero =>
        intro i hi
        exact contDiffOn_zero.mpr (fun x hx => (hder i (by omega) x hx).continuousAt.continuousWithinAt)
    | succ n ih =>
        intro i hi
        rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        refine ⟨fun x hx => (hder i (by omega) x hx).differentiableAt.differentiableWithinAt,
          by simp, ?_⟩
        have hinv : ContDiffOn ℝ (n : ℕ∞ω) (fun x : ℝ => x⁻¹) (Ioi 0) :=
          contDiff_id.contDiffOn.inv (fun x (hx : 0 < x) => hx.ne')
        exact (hinv.smul (ih (i + 1) (by omega))).congr fun x hx => (hder i (by omega) x hx).deriv
  have hiter : ∀ i : ℕ, i ≤ 6 → ∀ x : ℝ, 0 < x →
      (fun f : ℝ → ℂ => fun y : ℝ => y • deriv f y)^[i] (ZGammaSpec.sharp V) x =
        sharpMoment V i 1 x := by
    intro i
    induction i with
    | zero => simp [sharp_eq_moment_zero]
    | succ i ih =>
        intro hi x hx
        rw [Function.iterate_succ_apply']
        have he : (fun f : ℝ → ℂ => fun y : ℝ => y • deriv f y)^[i] (ZGammaSpec.sharp V)
            =ᶠ[𝓝 x] sharpMoment V i 1 := by
          filter_upwards [Ioi_mem_nhds hx] with y hy
          exact ih (by omega) y hy
        rw [he.deriv_eq, (hder i (by omega) x hx).deriv, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
  have hnormMom (i : ℕ) (hi : i ≤ 6) (c : ℝ) (h₀ : 0 ≤ c) (h₆ : c ≤ 6) (x : ℝ) (hx : 0 < x) :
      ‖sharpMoment V i c x‖ ≤ D * K * x ^ (-c) := by
    have hf := moment_vertical_integrable hV hx (hbound i (by omega) x hx) h₀ h₆
    have hb := moment_vertical_bound (hbound i (by omega) x hx) h₀ h₆
    have hmon := integral_mono hf.norm
      (integrable_heightWeight.const_mul ((A * K) * x ^ (-c))) hb
    rw [sharpMoment, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))]
    calc
      _ ≤ (1 / (2 * Real.pi)) * (∫ t : ℝ, ‖momentIntegrand V i x ((c : ℂ) + (t : ℂ) * Complex.I)‖) :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, ((A * K) * x ^ (-c)) * (1 / (1 + |t|) ^ 2) :=
        mul_le_mul_of_nonneg_left hmon (by positivity)
      _ = _ := by rw [integral_const_mul]; dsimp [D]; ring
  refine ⟨by simpa [sharp_eq_moment_zero] using hcont 6 0 (by decide), ?_⟩
  intro i hi x hx
  rw [hiter i hi x hx]
  apply (le_div_iff₀ (by positivity)).2
  by_cases hsmall : x ≤ 1
  · have hshift := sharpMoment_shift hV hx (hbound i (by omega) x hx)
      (mul_nonneg hA hK) (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num)
    rw [← hshift]
    have hn := hnormMom i hi 0 (by norm_num) (by norm_num) x hx
    simp at hn
    have hp : (1 + x) ^ 6 ≤ 64 := by
      calc
        _ ≤ (2 : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = _ := by norm_num
    calc
      _ ≤ (D * K) * 64 := mul_le_mul hn hp (by positivity) (by positivity)
      _ ≤ _ := by nlinarith
  · have hshift := sharpMoment_shift hV hx (hbound i (by omega) x hx)
      (mul_nonneg hA hK) (a := 1) (b := 6) (by norm_num) (by norm_num) (by norm_num)
    rw [hshift]
    have hn := hnormMom i hi 6 (by norm_num) (by norm_num) x hx
    have he : x ^ (-(6 : ℝ)) = (x ^ (6 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hx.le]
      norm_num
    rw [he] at hn
    have hp : (1 + x) ^ 6 ≤ (2 * x) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ (D * K * (x ^ 6)⁻¹) * (2 * x) ^ 6 := mul_le_mul hn hp (by positivity) (by positivity)
      _ = (D * K) * 64 := by rw [mul_pow]; field_simp; ring
      _ ≤ _ := by nlinarith

end

end LocalUniformity.ZGamma
