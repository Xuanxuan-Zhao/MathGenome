import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Perron
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open scoped BigOperators
open Set MeasureTheory intervalIntegral

namespace LocalUniformity.Perron

noncomputable section

def weight : PerronSpec.weightType := PerronSpec.weight

private theorem weight_le_one (T z : ℝ) : PerronSpec.weight T z ≤ 1 := by
  unfold PerronSpec.weight
  split
  · exact le_rfl
  · exact min_le_left _ _

private theorem weight_nonneg {T : ℝ} (hT : 0 ≤ T) (z : ℝ) :
    0 ≤ PerronSpec.weight T z := by
  unfold PerronSpec.weight
  split <;> positivity

private theorem distance_le_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hy' : y ≤ 2 * x) :
    |x - y| ≤ 2 * x * |Real.log (x / y)| := by
  rcases le_total y x with h | h
  · have hlog := Real.log_nonneg (show 1 ≤ x / y from (le_div_iff₀ hy).2 (by simpa))
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg hlog]
    have h' := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne', ← neg_sub (Real.log x), ← Real.log_div hx.ne' hy.ne'] at h'
    have he : y / x - 1 = (y - x) / x := by field_simp
    rw [he, le_div_iff₀ hx, neg_mul] at h'
    nlinarith
  · have hlog := Real.log_nonpos (div_nonneg hx.le hy.le)
        (show x / y ≤ 1 from (div_le_iff₀ hy).2 (by simpa))
    rw [abs_of_nonpos (sub_nonpos.2 h), abs_of_nonpos hlog]
    have h' := Real.log_le_sub_one_of_pos (div_pos hx hy)
    have he : x / y - 1 = (x - y) / y := by field_simp
    rw [he, le_div_iff₀ hy] at h'
    nlinarith

private theorem weight_le_distance {T x y : ℝ} (hT : 0 < T) (hx : 0 < x)
    (hy : 0 < y) (hy' : y ≤ 2 * x) :
    PerronSpec.weight T (x / y) ≤ 3 * (x / T) / (x / T + |x - y|) := by
  let d := x / T
  let r := |x - y|
  have hd : 0 < d := div_pos hx hT
  have hr : 0 ≤ r := abs_nonneg _
  change _ ≤ 3 * d / (d + r)
  by_cases hs : r ≤ 2 * d
  · exact (weight_le_one _ _).trans ((le_div_iff₀ (by positivity)).2 (by linarith))
  · have hr' : 0 < r := by linarith
    have hne : x / y ≠ 1 := by
      intro he
      have : x = y := by simpa using (div_eq_iff hy.ne').1 he
      simp [r, this] at hr'
    have hL := distance_le_log hx hy hy'
    change r ≤ 2 * x * |Real.log (x / y)| at hL
    have hl : 0 < |Real.log (x / y)| := by
      by_contra! h
      have : |Real.log (x / y)| = 0 := le_antisymm h (abs_nonneg _)
      rw [this, mul_zero] at hL
      linarith
    have hR : r ≤ (T * |Real.log (x / y)|) * (2 * d) := by
      convert hL using 1
      dsimp [d]
      field_simp
    rw [PerronSpec.weight, ite_eq_right hne]
    refine (min_le_right _ _).trans ?_
    calc
      (T * |Real.log (x / y)|)⁻¹ ≤ (2 * d) / r := by
        rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hT hl) hr']
        linarith
      _ ≤ 3 * d / (d + r) := by
        rw [div_le_div_iff₀ hr' (by positivity)]
        nlinarith [mul_nonneg hd.le (show 0 ≤ r - 2 * d by linarith)]

private theorem reciprocal_sum_le (d : ℝ) (M : ℕ) (hd : 0 < d) :
    (∑ k ∈ Finset.range (M + 1), (d + (k : ℝ))⁻¹) ≤
      d⁻¹ + Real.log ((d + M) / d) := by
  have hanti : AntitoneOn (fun t : ℝ => (t + d)⁻¹) (Icc (0 : ℝ) (0 + M)) := by
    intro u hu v _ huv
    exact inv_anti₀ (by linarith [hu.1]) (add_le_add_left huv d)
  have h := hanti.sum_le_integral
  rw [show (∫ t in (0 : ℝ)..0 + ↑M, (t + d)⁻¹) = Real.log ((d + M) / d) by
    rw [integral_comp_add_right, zero_add, zero_add, add_comm (M : ℝ) d]
    exact integral_inv_of_pos hd (by positivity)] at h
  rw [Finset.sum_range_succ']
  simpa [add_comm (d : ℝ), add_comm (∑ _ ∈ _, _)] using add_le_add_right h d⁻¹

theorem comparable_weight_bound : PerronSpec.comparableWeightBound := by
  refine ⟨6 * ((Real.log 2)⁻¹ + 2), by positivity, ?_⟩
  intro T x hT hx
  have hT' : 0 < T := by linarith
  have hx' : 0 < x := hT'.trans_le hx
  let d := x / T
  let M := ⌊2 * x⌋₊
  let a := ⌊x⌋₊
  let s := PerronSpec.comparableIntegers x
  let g := fun k : ℕ => 3 * d / (d + (k : ℝ))
  let f := fun n : ℕ => PerronSpec.weight T (x / (n : ℝ))
  have hd : 0 < d := div_pos hx' hT'
  have hd1 : 1 ≤ d := (le_div_iff₀ hT').2 (by simpa)
  have ha : a ≤ M := Nat.floor_mono (by linarith)
  have hM : (M : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
  have hn (n : ℕ) (hn : n ∈ s) : 0 < (n : ℝ) ∧ n ≤ M := by
    have h := Finset.mem_Icc.mp hn
    exact ⟨by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans h.1)),
      h.2⟩
  have hf (n k : ℕ) (hn' : n ∈ s) (hk : (k : ℝ) ≤ |x - (n : ℝ)|) : f n ≤ g k := by
    have hny := hn n hn'
    refine (weight_le_distance hT' hx' hny.1 ?_).trans ?_
    · exact (show (n : ℝ) ≤ M by exact_mod_cast hny.2).trans hM
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add_right hk d)
  -- Index each side of x by distance from the nearest integer on that side.
  have left :
      ∑ n ∈ s.filter (· ≤ a), f n ≤ ∑ k ∈ Finset.range (M + 1), g k := by
    apply Finset.sum_le_sum_of_injOn (fun n => a - n)
    · intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp at hij
      omega
    · intro k hk
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro n hn'
      obtain ⟨hns, hna⟩ := Finset.mem_filter.mp hn'
      refine hf n _ hns ?_
      rw [Nat.cast_sub hna]
      exact (sub_le_sub_right (Nat.floor_le hx'.le) _).trans (le_abs_self _)
    · intros
      positivity
  have right :
      ∑ n ∈ s.filter (fun n => ¬ n ≤ a), f n ≤ ∑ k ∈ Finset.range (M + 1), g k := by
    apply Finset.sum_le_sum_of_injOn (fun n => n - (a + 1))
    · intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp at hij
      omega
    · intro k hk
      obtain ⟨n, hn', rfl⟩ := Finset.mem_image.mp hk
      have hh := (hn n (Finset.mem_filter.mp hn').1).2
      exact Finset.mem_range.mpr (by omega)
    · intro n hn'
      obtain ⟨hns, hna⟩ := Finset.mem_filter.mp hn'
      refine hf n _ hns ?_
      rw [Nat.cast_sub (by omega : a + 1 ≤ n), Nat.cast_add, Nat.cast_one]
      have hh := Nat.lt_floor_add_one x
      change x < (a : ℝ) + 1 at hh
      have hh' := neg_le_abs (x - (n : ℝ))
      linarith
    · intros
      positivity
  have hLog : Real.log ((d + M) / d) ≤ 2 * Real.log (2 * T) := by
    rw [show 2 * Real.log (2 * T) = Real.log ((2 * T) ^ 2) by simp]
    apply Real.log_le_log (by positivity)
    have hxTd : x = T * d := by dsimp [d]; field_simp
    rw [div_le_iff₀ hd]
    have hpoly : 1 + 2 * T ≤ (2 * T) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hT) (show 0 ≤ 2 * T by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hpoly hd.le]
  have hOne : d⁻¹ ≤ (Real.log 2)⁻¹ * Real.log (2 * T) := by
    calc
      d⁻¹ ≤ 1 := by simpa using inv_anti₀ (show 0 < (1 : ℝ) by norm_num) hd1
      _ ≤ (Real.log 2)⁻¹ * Real.log (2 * T) := by
        rw [inv_mul_eq_div, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), one_mul]
        exact Real.log_le_log (by norm_num) (by linarith)
  change ∑ n ∈ s, f n ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s (· ≤ a)]
  calc
    _ ≤ (∑ k ∈ Finset.range (M + 1), g k) + ∑ k ∈ Finset.range (M + 1), g k :=
      add_le_add left right
    _ = 6 * d * ∑ k ∈ Finset.range (M + 1), (d + (k : ℝ))⁻¹ := by
      simp only [g, div_eq_mul_inv, ← Finset.mul_sum]
      ring
    _ ≤ 6 * d * (d⁻¹ + Real.log ((d + M) / d)) :=
      mul_le_mul_of_nonneg_left (reciprocal_sum_le d M hd) (by positivity)
    _ ≤ 6 * d * ((Real.log 2)⁻¹ * Real.log (2 * T) + 2 * Real.log (2 * T)) :=
      mul_le_mul_of_nonneg_left (add_le_add hOne hLog) (by positivity)
    _ = _ := by change _ = 6 * ((Real.log 2)⁻¹ + 2) * d * _; ring

open PerronSpec (linePoint)

private def expKernel (v : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((v : ℂ) * s) / s

private def vertical (F : ℂ → ℂ) (c T : ℝ) : ℂ :=
  ∫ t in -T..T, F (linePoint c t)

private def horizontal (F : ℂ → ℂ) (a b t : ℝ) : ℂ :=
  ∫ u in a..b, F (linePoint u t)

/-- The imaginary part of the counterclockwise boundary integral. -/
private def rectangle (F : ℂ → ℂ) (a b T : ℝ) : ℝ :=
  (horizontal F a b (-T)).im - (horizontal F a b T).im +
    (vertical F b T).re - (vertical F a T).re

@[simp] private theorem linePoint_re (c t : ℝ) : (linePoint c t).re = c := by
  simp [linePoint, Complex.mul_re]

@[simp] private theorem linePoint_im (c t : ℝ) : (linePoint c t).im = t := by
  simp [linePoint, Complex.mul_im]

private theorem linePoint_ne_zero_of_re {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    linePoint c t ≠ 0 := by
  intro h
  exact hc (by simpa using congrArg Complex.re h)

private theorem linePoint_ne_zero_of_im (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    linePoint c t ≠ 0 := by
  intro h
  exact ht (by simpa using congrArg Complex.im h)

private theorem continuous_linePoint_right (c : ℝ) : Continuous (linePoint c) := by
  unfold linePoint
  fun_prop

private theorem continuous_linePoint_left (t : ℝ) : Continuous (fun u => linePoint u t) := by
  unfold linePoint
  fun_prop

private theorem norm_expKernel (v c t : ℝ) :
    ‖expKernel v (linePoint c t)‖ = Real.exp (v * c) / ‖linePoint c t‖ := by
  simp [expKernel, Complex.norm_exp, Complex.mul_re]

private theorem norm_linePoint_ge_re (c t : ℝ) : |c| ≤ ‖linePoint c t‖ := by
  simpa using Complex.abs_re_le_norm (linePoint c t)

private theorem norm_linePoint_ge_im (c t : ℝ) : |t| ≤ ‖linePoint c t‖ := by
  simpa using Complex.abs_im_le_norm (linePoint c t)

private theorem rectangle_eq_zero {F : ℂ → ℂ} (a b T : ℝ)
    (hC : ContinuousOn F (uIcc a b ×ℂ uIcc (-T) T))
    (hD : ∀ z ∈ (Ioo (min a b) (max a b) ×ℂ Ioo (min (-T) T) (max (-T) T)) \
        ({0} : Set ℂ), DifferentiableAt ℂ F z) :
    rectangle F a b T = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    F (linePoint a (-T)) (linePoint b T) {0} (countable_singleton _)
    (by simpa using hC) (by simpa using hD)
  have he := congrArg Complex.im h
  simpa [rectangle, horizontal, vertical, linePoint, Complex.mul_im, smul_eq_mul] using he

private theorem rectangle_expKernel_of_pos {a b T v : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    rectangle (expKernel v) a b T = 0 := by
  refine rectangle_eq_zero a b T ?_ ?_
  · refine ContinuousOn.div (by fun_prop) continuous_id.continuousOn ?_
    intro z hz hz0
    rw [uIcc_of_le hab] at hz
    have hz' := hz.1.1
    simp [hz0, not_le_of_gt ha] at hz'
  · intro z hz
    exact DifferentiableAt.div (by fun_prop) differentiableAt_id
      (by simpa using hz.2)

private theorem rectangle_expKernel_sub_inv {a b T v : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hT : T ≠ 0) :
    rectangle (expKernel v) a b T = rectangle (fun z => z⁻¹) a b T := by
  -- The divided difference extends the pole-subtracted kernel continuously at zero.
  let F : ℂ → ℂ := fun z => Complex.exp ((v : ℂ) * z)
  have hF : Differentiable ℂ F := by dsimp [F]; fun_prop
  have hG : ∀ z : ℂ, z ≠ 0 → dslope F 0 z = expKernel v z - z⁻¹ := by
    intro z hz
    rw [dslope_of_ne F hz, slope_def_field]
    simp [F, expKernel, sub_div, one_div]
  have hC : Continuous (dslope F 0) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst z
      exact continuousAt_dslope_same.2 (hF _)
    · exact (differentiableAt_dslope_of_ne hz).2 (hF _) |>.continuousAt
  have hrect := rectangle_eq_zero a b T hC.continuousOn
    (fun z hz => (differentiableAt_dslope_of_ne (by simpa using hz.2)).2 (hF z))
  have hVert (c : ℝ) (hc : c ≠ 0) :
      vertical (dslope F 0) c T =
        vertical (expKernel v) c T - vertical (fun z => z⁻¹) c T := by
    have hN (t : ℝ) := linePoint_ne_zero_of_re hc t
    have hL := continuous_linePoint_right c
    unfold vertical
    rw [← integral_sub ((by unfold expKernel; fun_prop : Continuous
      (fun t => expKernel v (linePoint c t))).intervalIntegrable _ _)
      ((show Continuous (fun q => (linePoint c q)⁻¹) from hL.inv₀ hN).intervalIntegrable _ _)]
    exact integral_congr fun t _ => hG _ (hN t)
  have hHoriz (t : ℝ) (ht : t ≠ 0) :
      horizontal (dslope F 0) a b t =
        horizontal (expKernel v) a b t - horizontal (fun z => z⁻¹) a b t := by
    have hN (c : ℝ) := linePoint_ne_zero_of_im c ht
    have hL := continuous_linePoint_left t
    unfold horizontal
    rw [← integral_sub ((by unfold expKernel; fun_prop : Continuous
      (fun c => expKernel v (linePoint c t))).intervalIntegrable _ _)
      ((show Continuous (fun q => (linePoint q t)⁻¹) from hL.inv₀ hN).intervalIntegrable _ _)]
    exact integral_congr fun c _ => hG _ (hN c)
  unfold rectangle at hrect ⊢
  rw [hVert a ha, hVert b hb, hHoriz T hT, hHoriz (-T) (neg_ne_zero.mpr hT)] at hrect
  simp only [Complex.sub_re, Complex.sub_im] at hrect
  linarith

private theorem vertical_inv_re {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    (vertical (fun s => s⁻¹) c T).re = 2 * Real.arctan (T / c) := by
  have hcont : Continuous (fun t => (linePoint c t)⁻¹) :=
    (continuous_linePoint_right c).inv₀ (linePoint_ne_zero_of_re hc)
  have hre : ∀ t : ℝ, ((linePoint c t)⁻¹).re = c / (c ^ 2 + t ^ 2) := by
    intro t
    simp [Complex.inv_re, Complex.normSq_apply, sq]
  unfold vertical
  rw [← show (∫ t in -T..T, ((linePoint c t)⁻¹).re) =
    (∫ t in -T..T, (linePoint c t)⁻¹).re from
      intervalIntegral_re (hcont.intervalIntegrable (-T) T)]
  simp only [hre, integral_div_sq_add_sq, neg_div, Real.arctan_neg]
  ring

private theorem horizontal_inv_im (a b : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (horizontal (fun s => s⁻¹) a b t).im = -(Real.arctan (b / t) - Real.arctan (a / t)) := by
  have hcont : Continuous (fun u => (linePoint u t)⁻¹) :=
    (continuous_linePoint_left t).inv₀ (linePoint_ne_zero_of_im · ht)
  have him : ∀ u : ℝ, ((linePoint u t)⁻¹).im = -(t / (t ^ 2 + u ^ 2)) := by
    intro u
    simp [Complex.inv_im, Complex.normSq_apply, sq, add_comm, neg_div]
  unfold horizontal
  rw [← show (∫ u in a..b, ((linePoint u t)⁻¹).im) =
    (∫ u in a..b, (linePoint u t)⁻¹).im from intervalIntegral_im (hcont.intervalIntegrable a b)]
  simp [him, integral_div_sq_add_sq]

private theorem rectangle_expKernel_crossing {a b T : ℝ} (ha : a < 0) (hb : 0 < b)
    (hT : 0 < T) (v : ℝ) : rectangle (expKernel v) a b T = 2 * Real.pi := by
  rw [rectangle_expKernel_sub_inv ha.ne hb.ne' hT.ne', rectangle,
    horizontal_inv_im _ _ (neg_ne_zero.mpr hT.ne'), horizontal_inv_im _ _ hT.ne',
    vertical_inv_re hb.ne', vertical_inv_re ha.ne]
  have hpos : 0 < b / T := div_pos hb hT
  have hneg : a / T < 0 := div_neg_of_neg_of_pos ha hT
  rw [show T / b = (b / T)⁻¹ by rw [inv_div], show T / a = (a / T)⁻¹ by rw [inv_div],
    Real.arctan_inv_of_pos hpos, Real.arctan_inv_of_neg hneg]
  simp only [div_neg, Real.arctan_neg]
  ring


private theorem expKernel_continuous_right {c : ℝ} (hc : c ≠ 0) (v : ℝ) :
    Continuous (fun t => expKernel v (linePoint c t)) := by
  have hL := continuous_linePoint_right c
  exact Continuous.div (by fun_prop) hL (linePoint_ne_zero_of_re hc)

private theorem abs_vertical_re_le {c T : ℝ} (hc : c ≠ 0) (hT : 0 ≤ T) (v : ℝ) :
    |(vertical (expKernel v) c T).re| ≤ (2 * T) * (Real.exp (v * c) / |c|) := by
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold vertical
  refine (norm_integral_le_of_norm_le_const (C := Real.exp (v * c) / |c|) (fun t _ => ?_)).trans_eq ?_
  · rw [norm_expKernel]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr hc)
      (norm_linePoint_ge_re c t)
  · rw [abs_of_nonneg (by linarith : 0 ≤ T - -T)]
    ring

private theorem abs_horizontal_im_le {a b t v : ℝ}
    (hab : a ≤ b) (ht : t ≠ 0) (hv : v ≠ 0) :
    |(horizontal (expKernel v) a b t).im| ≤
      max (Real.exp (v * a)) (Real.exp (v * b)) / (|t| * |v|) := by
  have hL := continuous_linePoint_left t
  have hcont : Continuous (fun u => expKernel v (linePoint u t)) := by
    exact Continuous.div (by fun_prop) hL (linePoint_ne_zero_of_im · ht)
  have he : (∫ u in a..b, Real.exp (v * u)) =
      (Real.exp (v * b) - Real.exp (v * a)) / v := by
    have hcont' : Continuous (fun u => Real.exp (v * u)) := by fun_prop
    rw [sub_div]
    refine integral_eq_sub_of_hasDerivAt (f := fun u => Real.exp (v * u) / v) (fun u _ => ?_) (hcont'.intervalIntegrable _ _)
    convert (((hasDerivAt_id u).const_mul v).exp.div_const v) using 1
    dsimp
    field_simp
    rfl
  have hcont' : Continuous (fun u => Real.exp (v * u) / |t|) := by fun_prop
  refine (Complex.abs_im_le_norm _).trans ?_
  unfold horizontal
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  calc
    (∫ u in a..b, ‖expKernel v (linePoint u t)‖) ≤
        ∫ u in a..b, Real.exp (v * u) / |t| :=
      integral_mono_on hab (hcont.norm.intervalIntegrable _ _) (hcont'.intervalIntegrable _ _)
        (fun u _ => by
          rw [norm_expKernel]
          exact div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr ht)
            (norm_linePoint_ge_im u t))
    _ = |(∫ u in a..b, Real.exp (v * u) / |t|)| :=
      (abs_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ => by positivity)).symm
    _ = |Real.exp (v * b) - Real.exp (v * a)| / (|t| * |v|) := by
      rw [intervalIntegral.integral_div, he, div_div, abs_div, abs_mul, abs_abs, mul_comm |v|]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [abs_le]
      constructor <;>
        linarith [Real.exp_pos (v * a), Real.exp_pos (v * b),
          le_max_left (Real.exp (v * a)) (Real.exp (v * b)),
          le_max_right (Real.exp (v * a)) (Real.exp (v * b))]

open scoped ComplexConjugate in
private theorem vertical_expKernel_im (v c T : ℝ) :
    (vertical (expKernel v) c T).im = 0 := by
  have hpoint (t : ℝ) : linePoint c (-t) = conj (linePoint c t) := by
    apply Complex.ext <;> simp
  have he (t : ℝ) : expKernel v (linePoint c (-t)) = conj (expKernel v (linePoint c t)) := by
    rw [hpoint, expKernel, expKernel, map_div₀, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  have h := intervalIntegral.integral_comp_neg (a := -T) (b := T)
    (fun t => expKernel v (linePoint c t))
  simp only [neg_neg, he, intervalIntegral_conj] at h
  change conj (vertical (expKernel v) c T) = vertical (expKernel v) c T at h
  have him := congrArg Complex.im h
  rw [Complex.conj_im] at him
  linarith

private theorem vertical_expKernel_large {c T v : ℝ} (hc : 0 < c) (hT : 0 < T) (hv : v ≠ 0) :
    |(if 0 ≤ v then 2 * Real.pi else 0) - (vertical (expKernel v) c T).re| ≤
      4 * (Real.exp (v * c) / (T * |v|)) := by
  -- At real part ±R the reciprocal denominator alone gives the required far-side bound.
  let R := T ^ 2 * |v| + c + 1
  let B := Real.exp (v * c) / (T * |v|)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hRc : c < R := by dsimp [R]; nlinarith [sq_nonneg T, abs_nonneg v]
  have hRT : T ^ 2 * |v| ≤ R := by dsimp [R]; linarith
  have hv' : 0 < |v| := abs_pos.mpr hv
  have hV (r : ℝ) (hr : |r| = R) (he : Real.exp (v * r) ≤ Real.exp (v * c)) :
      |(vertical (expKernel v) r T).re| ≤ 2 * B := by
    have hr' : r ≠ 0 := by intro hn; subst r; simp at hr; linarith
    refine (abs_vertical_re_le hr' hT.le v).trans ?_
    rw [hr]
    calc
      2 * T * (Real.exp (v * r) / R) ≤ 2 * T * (Real.exp (v * c) / R) := by gcongr
      _ ≤ 2 * B := by
        rw [show 2 * B = (2 * T * Real.exp (v * c)) / (T ^ 2 * |v|) by
          dsimp [B]; field_simp]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hRT
  have hHoriz (a b : ℝ) (hab : a ≤ b)
      (he : max (Real.exp (v * a)) (Real.exp (v * b)) = Real.exp (v * c))
      (t : ℝ) (ht : |t| = T) : |(horizontal (expKernel v) a b t).im| ≤ B := by
    have ht' : t ≠ 0 := by intro hn; subst t; simp at ht; linarith
    simpa only [he, ht, B] using abs_horizontal_im_le hab ht' hv
  by_cases h : 0 ≤ v
  · have he : Real.exp (v * (-R)) ≤ Real.exp (v * c) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) h)
    have hb1 := hHoriz (-R) c (by linarith) (max_eq_right he) (-T) (by simp [hT.le])
    have hb2 := hHoriz (-R) c (by linarith) (max_eq_right he) T (abs_of_pos hT)
    have hb3 := hV (-R) (by simp [hR.le]) he
    have hrect := rectangle_expKernel_crossing (neg_neg_of_pos hR) hc hT v
    unfold rectangle at hrect
    simp only [ite_eq_left h]
    change _ ≤ 4 * B
    rw [abs_le] at hb1 hb2 hb3 ⊢
    constructor <;> linarith
  · have he : Real.exp (v * R) ≤ Real.exp (v * c) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hRc.le (le_of_not_ge h))
    have hb1 := hHoriz c R hRc.le (max_eq_left he) (-T) (by simp [hT.le])
    have hb2 := hHoriz c R hRc.le (max_eq_left he) T (abs_of_pos hT)
    have hb3 := hV R (abs_of_pos hR) he
    have hrect := rectangle_expKernel_of_pos (v := v) (T := T) hc hRc.le
    unfold rectangle at hrect
    simp only [ite_eq_right h]
    change _ ≤ 4 * B
    rw [abs_le] at hb1 hb2 hb3 ⊢
    constructor <;> linarith


private theorem vertical_expKernel_small {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T)
    (v : ℝ) (hv : T * |v| ≤ 1) :
    ‖vertical (expKernel v) c T‖ ≤ (Real.pi + 2) * Real.exp (v * c) := by
  let E := Real.exp (v * c)
  have hE : 0 < E := Real.exp_pos _
  have h0 : expKernel 0 = fun s => s⁻¹ := by ext s; simp [expKernel, one_div]
  have hbase : ‖vertical (expKernel 0) c T‖ ≤ Real.pi := by
    have him := vertical_expKernel_im 0 c T
    have he : vertical (expKernel 0) c T = ↑(2 * Real.arctan (T / c)) := by
      apply Complex.ext
      · simpa only [h0, Complex.ofReal_re] using vertical_inv_re hc.ne' T
      · simpa using him
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith [Real.arctan_lt_pi_div_two (T / c)]
  -- Removing the constant phase leaves a numerator bounded by |v t|.
  have hdiff (t : ℝ) :
      ‖expKernel v (linePoint c t) - (E : ℂ) * expKernel 0 (linePoint c t)‖ ≤ E * |v| := by
    have hsplit : (v : ℂ) * linePoint c t =
        (↑(v * c) : ℂ) + Complex.I * (↑(v * t) : ℂ) := by
      push_cast
      unfold linePoint
      ring
    have heq : expKernel v (linePoint c t) - (E : ℂ) * expKernel 0 (linePoint c t) =
        (E : ℂ) * ((Complex.exp (Complex.I * (↑(v * t) : ℂ)) - 1) / linePoint c t) := by
      simp only [expKernel, hsplit, Complex.exp_add, Complex.ofReal_exp, E,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hE.le, norm_div]
    gcongr
    calc
      ‖Complex.exp (Complex.I * (↑(v * t) : ℂ)) - 1‖ / ‖linePoint c t‖ ≤
          |v * t| / ‖linePoint c t‖ := by
        exact div_le_div_of_nonneg_right Real.norm_exp_I_mul_ofReal_sub_one_le (norm_nonneg _)
      _ ≤ |v| := by
        rw [div_le_iff₀ (norm_pos_iff.mpr (linePoint_ne_zero_of_re hc.ne' _)), abs_mul]
        exact mul_le_mul_of_nonneg_left (norm_linePoint_ge_im c t) (abs_nonneg _)
  have hbound :
      ‖vertical (expKernel v) c T - (E : ℂ) * vertical (expKernel 0) c T‖ ≤
        E * |v| * (2 * T) := by
    unfold vertical
    rw [← intervalIntegral.integral_const_mul,
      ← integral_sub ((expKernel_continuous_right hc.ne' v).intervalIntegrable _ _)
        (((expKernel_continuous_right hc.ne' 0).const_mul (E : ℂ)).intervalIntegrable _ _)]
    have h := norm_integral_le_of_norm_le_const (a := -T) (b := T) (fun t _ => hdiff t)
    simpa only [abs_of_nonneg (show 0 ≤ 2 * T by positivity),
      show T - -T = 2 * T by ring] using h
  calc
    _ ≤ ‖vertical (expKernel v) c T - (E : ℂ) * vertical (expKernel 0) c T‖ +
        ‖(E : ℂ) * vertical (expKernel 0) c T‖ := norm_le_norm_sub_add _ _
    _ ≤ E * |v| * (2 * T) + E * Real.pi := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hE.le]
      exact add_le_add hbound (mul_le_mul_of_nonneg_left hbase hE.le)
    _ ≤ _ := by
      change _ ≤ (Real.pi + 2) * E
      nlinarith [mul_le_mul_of_nonneg_left hv hE.le]

private def step (v : ℝ) : ℂ := if 0 ≤ v then 1 else 0

private def kernel (c T v : ℝ) : ℂ :=
  vertical (expKernel v) c T / (↑(2 * Real.pi) : ℂ)

private theorem step_sub_kernel {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (v : ℝ) :
    ‖step v - kernel c T v‖ ≤
      4 * Real.exp (v * c) * (if v = 0 then 1 else min 1 ((T * |v|)⁻¹)) := by
  let D := 2 * Real.pi
  let E := Real.exp (v * c)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := Real.exp_pos _
  have hpi := Real.pi_gt_three
  have hform : step v - kernel c T v =
      ((D : ℂ) * step v - vertical (expKernel v) c T) / (D : ℂ) := by
    unfold kernel
    have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    change _ - _ / (D : ℂ) = _
    field_simp
  rw [hform, norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le, div_le_iff₀ hD]
  by_cases hv : T * |v| ≤ 1
  · have hw : (if v = 0 then 1 else min 1 ((T * |v|)⁻¹)) = 1 := by
      by_cases hz : v = 0
      · simp [hz]
      · simp only [ite_eq_right hz]
        apply min_eq_left
        rw [inv_eq_one_div, le_div_iff₀ (mul_pos hT (abs_pos.mpr hz)), one_mul]
        exact hv
    rw [hw]
    have hstep : ‖(D : ℂ) * step v‖ ≤ D * E := by
      unfold step
      split
      · rename_i hv'
        rw [mul_one, Complex.norm_real, Real.norm_of_nonneg hD.le]
        exact le_mul_of_one_le_right hD.le (Real.one_le_exp (mul_nonneg hv' hc.le))
      · simpa using mul_nonneg hD.le hE.le
    refine (norm_sub_le _ _).trans ?_
    have hsmall := vertical_expKernel_small hc hT.le v hv
    change _ ≤ 4 * E * 1 * D
    nlinarith [mul_nonneg hE.le (show 0 ≤ 4 * D - (D + Real.pi + 2) by dsimp [D]; linarith)]
  · have hz : v ≠ 0 := by intro he; simp [he] at hv
    have htv : 0 < T * |v| := mul_pos hT (abs_pos.mpr hz)
    have hw : (if v = 0 then 1 else min 1 ((T * |v|)⁻¹)) = (T * |v|)⁻¹ := by
      simp only [ite_eq_right hz]
      exact min_eq_right ((inv_le_one₀ htv).2 (le_of_not_ge hv))
    have he : (D : ℂ) * step v - vertical (expKernel v) c T =
        (↑((if 0 ≤ v then D else 0) - (vertical (expKernel v) c T).re) : ℂ) := by
      apply Complex.ext
      · by_cases hs : 0 ≤ v <;> simp [step, hs]
      · by_cases hs : 0 ≤ v <;> simp [step, hs, vertical_expKernel_im]
    rw [he, Complex.norm_real, Real.norm_eq_abs, hw]
    refine (vertical_expKernel_large hc hT hz).trans ?_
    change 4 * (E / (T * |v|)) ≤ 4 * E * (T * |v|)⁻¹ * D
    rw [div_eq_mul_inv, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by dsimp [D]; linarith)


private theorem step_sub_kernel_for_ratio {c T z : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hz : 0 < z) :
    ‖step (Real.log z) - kernel c T (Real.log z)‖ ≤
      4 * z ^ c * PerronSpec.weight T z := by
  have he : Real.log z = 0 ↔ z = 1 :=
    ⟨Real.eq_one_of_pos_of_log_eq_zero hz, fun h => by simp [h]⟩
  simpa only [he, PerronSpec.weight, Real.rpow_def_of_pos hz] using
    step_sub_kernel hc hT (Real.log z)

private theorem log_ratio_nonneg_iff {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 ≤ Real.log (x / (n + 1 : ℝ)) ↔ n < ⌊x⌋₊ := by
  have hn : 0 < (n + 1 : ℝ) := by positivity
  rw [Real.log_nonneg_iff (div_pos hx hn), le_div_iff₀ hn, one_mul,
    Nat.lt_iff_add_one_le, Nat.le_floor_iff hx.le, Nat.cast_add, Nat.cast_one]

private theorem partial_sum_eq_tsum_step (b : ArithmeticSequence) {x : ℝ} (hx : 0 < x) :
    (∑ n ∈ initialSegment ⌊x⌋₊, b n) =
      ∑' n : ℕ, b (n + 1) * step (Real.log (x / (n + 1 : ℝ))) := by
  rw [tsum_eq_sum (s := Finset.range ⌊x⌋₊)]
  · unfold initialSegment
    rw [show Finset.Icc 1 ⌊x⌋₊ = Finset.Ico 1 (⌊x⌋₊ + 1) by
      ext n; simp, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, step, log_ratio_nonneg_iff hx]
    exact Finset.sum_congr rfl fun n hn => by
      simp [Finset.mem_range.mp hn, add_comm]
  · intro n hn
    simp [step, log_ratio_nonneg_iff hx, Finset.mem_range.mpr.mt hn]

private theorem summable_amplitudes {b : ArithmeticSequence} {c x : ℝ}
    (hx : 0 < x) (hb : PerronSpec.absolutelyConvergent b c) :
    Summable fun n : ℕ => ‖b (n + 1)‖ * (x / (n + 1 : ℝ)) ^ c := by
  have h : Summable fun n : ℕ => x ^ c * (‖b (n + 1)‖ * (n + 1 : ℝ) ^ (-c)) :=
    hb.mul_left _
  convert h using 1
  ext n
  rw [Real.div_rpow hx.le (by positivity), Real.rpow_neg (by positivity)]
  ring

private theorem verticalTerm_eq_tsum_kernel (b : ArithmeticSequence) {c T x : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hx : 0 < x) (hb : PerronSpec.absolutelyConvergent b c) :
    PerronSpec.verticalTerm b c T x =
      ∑' n : ℕ, b (n + 1) * kernel c T (Real.log (x / (n + 1 : ℝ))) := by
  let v := fun n : ℕ => Real.log (x / (n + 1 : ℝ))
  let F := fun (n : ℕ) (t : ℝ) => b (n + 1) * expKernel (v n) (linePoint c t)
  let A := fun n : ℕ => ‖b (n + 1)‖ * (x / (n + 1 : ℝ)) ^ c
  have hA : Summable A := summable_amplitudes hx hb
  have hnorm (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ A n / c := by
    have hpow : Real.exp (v n * c) = (x / (n + 1 : ℝ)) ^ c :=
      (Real.rpow_def_of_pos (by positivity) _).symm
    rw [show ‖F n t‖ = ‖b (n + 1)‖ * ‖expKernel (v n) (linePoint c t)‖ by
          exact norm_mul _ _, norm_expKernel, hpow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hc
      (by simpa [abs_of_pos hc] using norm_linePoint_ge_re c t)
  have hcont (n : ℕ) : Continuous (F n) :=
    (expKernel_continuous_right hc.ne' _).const_mul _
  have hswap : (∫ t in -T..T, ∑' n, F n t) = ∑' n, ∫ t in -T..T, F n t := by
    have hab : -T ≤ T := by linarith
    simp only [integral_of_le hab]
    let μ := (volume : Measure ℝ).restrict (Ioc (-T) T)
    have hInt (n : ℕ) : Integrable (F n) μ := ((hcont n).intervalIntegrable (-T) T).1
    symm
    refine integral_tsum_of_summable_integral_norm hInt ?_
    refine ((hA.div_const c).mul_left (2 * T)).of_nonneg_of_le
      (fun n => integral_nonneg (fun t => norm_nonneg (F n t))) (fun n => ?_)
    calc
      (∫ t, ‖F n t‖ ∂μ) ≤ ∫ _t, A n / c ∂μ :=
        integral_mono (hInt n).norm (integrable_const _) (hnorm n)
      _ = 2 * T * (A n / c) := by
        rw [MeasureTheory.integral_const]
        simp [μ, Real.volume_real_Ioc_of_le hab,
          show T - -T = 2 * T by ring]
  have hintegrand (t : ℝ) :
      PerronSpec.dirichletSeries b (linePoint c t) *
        PerronSpec.positivePower x (linePoint c t) / linePoint c t = ∑' n, F n t := by
    unfold PerronSpec.dirichletSeries
    rw [← tsum_mul_right, ← tsum_div_const]
    congr 1
    funext n
    have hn : 0 < (n + 1 : ℝ) := by positivity
    have he : (Real.log (n + 1 : ℝ) : ℂ) * (-linePoint c t) +
        (Real.log x : ℂ) * linePoint c t = (v n : ℂ) * linePoint c t := by
      dsimp [v]
      rw [Real.log_div hx.ne' hn.ne', Complex.ofReal_sub]
      ring
    change _ = b (n + 1) * expKernel (v n) (linePoint c t)
    rw [PerronSpec.positivePower, PerronSpec.positivePower, mul_assoc, ← Complex.exp_add, he]
    simp only [expKernel, mul_div_assoc]
  unfold PerronSpec.verticalTerm
  simp_rw [hintegrand]
  rw [hswap, ← tsum_div_const]
  congr 1
  funext n
  unfold F kernel vertical
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem truncated_formula : PerronSpec.truncatedFormula := by
  refine ⟨4, by norm_num, ?_⟩
  intro b c T x hc hT hx hb
  have hT' : 0 < T := by linarith
  let v := fun n : ℕ => Real.log (x / (n + 1 : ℝ))
  let A := fun n : ℕ => ‖b (n + 1)‖ * (x / (n + 1 : ℝ)) ^ c
  let G := fun n : ℕ => A n * PerronSpec.weight T (x / (n + 1 : ℝ))
  let S := fun n : ℕ => b (n + 1) * step (v n)
  let K := fun n : ℕ => b (n + 1) * kernel c T (v n)
  have hA : Summable A := summable_amplitudes hx hb
  have hG : Summable G := hA.of_nonneg_of_le
    (fun n => mul_nonneg (by dsimp [A]; positivity) (weight_nonneg hT'.le _))
    (fun n => mul_le_of_le_one_right (by dsimp [A]; positivity) (weight_le_one _ _))
  have hSK (n : ℕ) : ‖S n - K n‖ ≤ 4 * G n := by
    dsimp [S, K, G, A, v]
    rw [← mul_sub, norm_mul]
    calc
      _ ≤ ‖b (n + 1)‖ * (4 * (x / (n + 1 : ℝ)) ^ c * PerronSpec.weight T (x / (n + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left (step_sub_kernel_for_ratio hc hT' (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  have hSummableS : Summable S := by
    apply summable_of_ne_finset_zero (s := Finset.range ⌊x⌋₊)
    intro n hn
    have hn' : ¬ n < ⌊x⌋₊ := by simpa using hn
    have hneg : ¬ 0 ≤ v n := (log_ratio_nonneg_iff hx n).mp.mt hn'
    simp [S, step, hneg]
  have hSummableSK : Summable (fun n => S n - K n) := (hG.mul_left 4).of_norm_bounded hSK
  have hSummableK : Summable K := by
    simpa only [sub_sub_cancel] using hSummableS.sub hSummableSK
  rw [partial_sum_eq_tsum_step b hx, verticalTerm_eq_tsum_kernel b hc hT' hx hb]
  change ‖(∑' n, S n) - (∑' n, K n)‖ ≤ 4 * ∑' n, G n
  rw [← hSummableS.tsum_sub hSummableK, ← tsum_mul_left]
  exact tsum_of_norm_bounded (hG.mul_left 4).hasSum hSK

end
end LocalUniformity.Perron
