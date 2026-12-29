import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SeparatedDecay
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderLaurent
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section
open Real MeasureTheory
open Complex (I)
namespace JointExpansions.AN14.Decay

private lemma top (n : ℕ) (z : ℝ) (hz : 0 < z) (hz' : z < 1) (x : ℝ) :
    let a := arcosh (1/z)
    let d := √(1-z^2)
    phase n z (x + a*I) =
      (exp (-(n : ℝ)*(a-d)) : ℂ) * exp (-(n*d) * (1 - cos x)) *
        (Complex.cos (n * ((x : ℂ) - Complex.sin x)) +
          Complex.sin (n * ((x : ℂ) - Complex.sin x)) * I) := by
  dsimp only
  have h : 1 ≤ 1/z := (le_div_iff₀ hz).2 (by linarith)
  have hc : (z : ℂ) * Complex.cosh (arcosh (1/z)) = 1 := by
    rw [← Complex.ofReal_cosh, cosh_arcosh h, ← Complex.ofReal_mul,
      mul_one_div_cancel hz.ne', Complex.ofReal_one]
  have hs : (z : ℂ) * Complex.sinh (arcosh (1/z)) = ↑(√(1-z^2)) := by
    rw [← Complex.ofReal_sinh, sinh_arcosh h, ← Complex.ofReal_mul,
      ← sqrt_sq hz.le, ← sqrt_mul (sq_nonneg z)]
    congr 2
    rw [sqrt_sq hz.le]
    field_simp
  unfold phase
  rw [← Complex.exp_mul_I, Complex.ofReal_exp, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add, Complex.sin_add, Complex.cos_mul_I,
    Complex.sin_mul_I]
  congr 1
  push_cast
  linear_combination -I * n * Complex.sin x * hc +
    n * Complex.cos x * hs - n * z * Complex.cos x * Complex.sinh (arcosh (1/z)) * Complex.I_sq + n * (arcosh (1/z) : ℂ) * Complex.I_sq

private lemma edges (n : ℕ) (z a : ℝ) :
    (∫ y : ℝ in 0..a, phase n z (π + y*I)) =
      ∫ y : ℝ in 0..a, phase n z (-π + y*I) := by
  apply intervalIntegral.integral_congr
  intro y _
  unfold phase
  dsimp only
  rw [show (π : ℂ) + y*I = -π + y*I + 2*π by ring, Complex.sin_add_two_pi]
  conv_lhs =>
    arg 1
    rw [show ∀ u v : ℂ, I * (n * (u + 2*π) - v) =
      I * (n*u-v) + n * (2*π*I) from fun u v => by ring]
  rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem shift : Specs.shift := by
  intro n z hz hz'
  let a := arcosh (1/z)
  let d := √(1-z^2)
  refine ⟨edges n z a, ?_⟩
  have hd : Differentiable ℂ (phase n z) := by unfold phase; fun_prop
  have rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (phase n z)
    (-(π : ℂ)) (⟨π,a⟩ : ℂ) hd.differentiableOn
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
    neg_zero, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_neg, edges,
    add_sub_cancel_right, sub_eq_zero] at rect
  rw [(cylinder_integer_series n _).1, AN15.besselJ_circle]
  simp_rw [Complex.ofReal_sin]
  change _ * (∫ x : ℝ in -π..π, phase n z x) = _
  rw [rect, mul_assoc]
  congr 1
  let f : ℝ → ℂ := fun x => phase n z (x + a*I)
  have hf : Continuous f := hd.continuous.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + a*I))
  have hneg : (∫ x in -π..π, f (-x)) = ∫ x in -π..π, f x := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  change 2 * (∫ x in -π..π, f x) = _
  rw [two_mul, ← hneg]
  rw [show (∫ x in -π..π, f (-x)) + (∫ x in -π..π, f (-x)) =
        (∫ x in -π..π, f x) + (∫ x in -π..π, f (-x)) by rw [hneg],
    ← intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      ((show Continuous (fun x => f (-x)) from hf.comp continuous_neg).intervalIntegrable _ _),
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [f, a, kernel]
  rw [top n z hz hz', top n z hz hz', cos_neg, Complex.ofReal_neg, Complex.sin_neg,
    show (n : ℂ) * (-↑x - -Complex.sin x) = -(n * ((x : ℂ) - Complex.sin x)) by ring,
    Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

private lemma quartic (x : ℝ) : x^2/2 - (1 - cos x) ≤ x^4 := by
  have h : x^2 - sin x ^ 2 ≤ x^4 / 3 := by
    calc
      _ = (x - sin x)*(x + sin x) := by ring
      _ ≤ |x - sin x| * |x + sin x| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (|x|^3/6) * (|x| + |x|) := by
        exact mul_le_mul (abs_sub_sin_le _) ((abs_add_le _ _).trans
          (add_le_add le_rfl abs_sin_le_abs)) (abs_nonneg _) (by positivity)
      _ = x^4 / 3 := by
        rw [show x^4 = |x|^4 by rw [Even.pow_abs (by decide : Even 4)]]
        ring
  nlinarith [sin_sq_add_cos_sq x, sq_nonneg (1-cos x), sq_nonneg (x^2)]

private lemma sixth (n x : ℝ) : 1 - cos (n*(x-sin x)) ≤ n^2*x^6 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_sin_le x) 2
  rw [sq_abs, div_pow, ← pow_mul, show 3*2 = 6 by decide,
    Even.pow_abs (by decide : Even 6)] at h
  have h' : (x - sin x)^2 ≤ x^6 := by nlinarith [sq_nonneg (x^3)]
  have hc := one_sub_sq_div_two_le_cos (x := n*(x-sin x))
  rw [mul_pow] at hc
  nlinarith [mul_le_mul_of_nonneg_left h' (sq_nonneg n), sq_nonneg (n*(x-sin x))]

private lemma local_error {n d : ℝ} (hn : 0 < n) (hd : 0 < d) (hd' : d ≤ 1)
    (x : ℝ) :
    |kernel n d x - exp (-(n*d/2)*x^2)| ≤
      (n*x^4+n^2*x^6)*exp (-(n*d)*(1-cos x)) := by
  let a := -(n*d)*(1-cos x)
  let b := -(n*d/2)*x^2
  have h : b ≤ a := by
    dsimp [a,b]
    nlinarith [mul_le_mul_of_nonneg_left
      (one_sub_sq_div_two_le_cos (x := x)) (show 0 ≤ n*d by positivity)]
  have he : exp a - exp b ≤ n*x^4 * exp a := by
    have ha : a-b ≤ n*x^4 := by
      calc
        _ = n*d*(x^2/2-(1-cos x)) := by unfold a b; ring
        _ ≤ n*d*x^4 := mul_le_mul_of_nonneg_left (quartic x) (by positivity)
        _ ≤ n*1*x^4 := by gcongr
        _ = _ := by ring
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add, sub_add_cancel] at ht
    nlinarith [mul_le_mul_of_nonneg_right ha (exp_pos a).le]
  unfold kernel
  change |exp a * cos (n*(x-sin x)) - exp b| ≤ _ * exp a
  apply abs_le.mpr
  constructor
  · nlinarith [exp_le_exp.mpr h, mul_le_mul_of_nonneg_right (sixth n x) (exp_pos a).le,
      show 0 ≤ n*x^4*exp a by positivity]
  · nlinarith [mul_le_mul_of_nonneg_left (cos_le_one (n*(x-sin x))) (exp_pos a).le,
      show 0 ≤ n^2*x^6*exp a by positivity]

private def weight (c : ℝ) := 1/c + 2/c^2 + 6/c^3

private lemma absorb {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (t+t^2+t^3)*exp (-(2*c)*t) ≤ weight c * exp (-c*t) := by
  have aux (k : ℕ) : t^k ≤ ((k.factorial : ℝ)/c^k)*exp (c*t) := by
    have h := Real.pow_div_factorial_le_exp (c*t) (mul_nonneg hc.le ht) k
    rw [mul_pow] at h
    field_simp at h ⊢
    nlinarith
  have h := add_le_add (add_le_add (aux 1) (aux 2)) (aux 3)
  norm_num [Nat.factorial] at h
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  unfold weight
  rw [← add_mul, ← add_mul, mul_assoc, ← exp_add]
  ring_nf

private lemma global_error {n d c : ℝ} (hn : 0 < n) (hd : 0 < d) (hd' : d ≤ 1)
    (hc : 0 < c) (hc₁ : 2*c ≤ d*(2/π^2)) (hc₂ : 2*c ≤ d/2) (x : ℝ) :
    |(Set.Ioc (-π) π).indicator (kernel n d) x - exp (-(n*d/2)*x^2)| ≤
      weight c / n * exp (-(c*n)*x^2) := by
  let t := n*x^2
  have ht : 0 ≤ t := by unfold t; positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hn, mul_comm _ n,
    show -(c*n)*x^2 = -c*t by unfold t; ring]
  refine le_trans ?_ (absorb hc ht)
  by_cases hx : x ∈ Set.Ioc (-π) π
  · rw [Set.indicator_of_mem hx]
    refine (mul_le_mul_of_nonneg_left (local_error hn hd hd' x) hn.le).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul _ _ (exp_pos _).le (by positivity)
    · unfold t
      linarith [show 0 ≤ n*x^2 by positivity]
    · apply exp_le_exp.mpr
      have h := cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨hx.1.le,hx.2⟩)
      have h' : 2*c*x^2 ≤ d*(1-cos x) := by
        nlinarith [mul_le_mul_of_nonneg_right hc₁ (sq_nonneg x),
          mul_le_mul_of_nonneg_left h hd.le]
      unfold t
      nlinarith [mul_le_mul_of_nonneg_left h' hn.le]
  · rw [Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_of_pos (exp_pos _)]
    have h : 1 ≤ |x| := by
      by_contra! h
      have hh := abs_lt.mp (h.trans (by linarith [two_le_pi] : (1:ℝ) < π))
      exact hx ⟨hh.1,hh.2.le⟩
    have hs : 1 ≤ x^2 := by simpa using pow_le_pow_left₀ zero_le_one h 2
    apply mul_le_mul _ _ (exp_pos _).le (by positivity)
    · have hnt : n ≤ t := le_mul_of_one_le_right hn.le hs
      linarith [sq_nonneg t, show 0 ≤ t^3 by positivity]
    · apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hc₂ ht, show t = n*x^2 by rfl,
        mul_le_mul_of_nonneg_right hc₂ (show 0 ≤ n*x^2 by positivity)]

private lemma integrated_error {n d c : ℝ} (hn : 0 < n) (hd : 0 < d) (hd' : d ≤ 1)
    (hc : 0 < c) (hc₁ : 2*c ≤ d*(2/π^2)) (hc₂ : 2*c ≤ d/2) :
    |(∫ x in -π..π, kernel n d x) - √(2*π/(n*d))| ≤
      weight c * √(π/c) / (n*√n) := by
  have hp : -π ≤ π := by linarith [pi_pos]
  have hk : Continuous (kernel n d) := by unfold kernel; fun_prop
  have hi : Integrable ((Set.Ioc (-π) π).indicator (kernel n d)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mp (hk.intervalIntegrable _ _))
  have hg := integrable_exp_neg_mul_sq (show 0 < n*d/2 by positivity)
  have hu := (integrable_exp_neg_mul_sq (show 0 < c*n by positivity)).const_mul (weight c/n)
  rw [intervalIntegral.integral_of_le hp, ← integral_indicator measurableSet_Ioc,
    show 2*π/(n*d) = π/(n*d/2) by ring, ← integral_gaussian, ← integral_sub hi hg,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hu (Filter.Eventually.of_forall fun x => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact global_error hn hd hd' hc hc₁ hc₂ x
  · rw [integral_const_mul, integral_gaussian, show π/(c*n) = π/c/n by ring,
      Real.sqrt_div (by positivity : 0 ≤ π/c)]
    ring

theorem estimate : Specs.estimate := by
  intro K hK hsub
  rcases K.eq_empty_or_nonempty with he|hne
  · subst K
    exact ⟨1, one_pos, fun _ _ _ h => False.elim h⟩
  have pos : ∀ z ∈ K, 0 < √(1-z^2) := by
    intro z hz
    obtain ⟨h₀,h₁⟩ := hsub hz
    exact sqrt_pos.mpr (by nlinarith)
  obtain ⟨y,hy,hmin⟩ := hK.exists_isMinOn hne
    (show ContinuousOn (fun z : ℝ => √(1-z^2)) K by fun_prop)
  let m := √(1-y^2)
  let c := min (m*(2/π^2)/2) (m/4)
  have hm : 0 < m := pos y hy
  have hc : 0 < c := by unfold c; positivity
  refine ⟨weight c * √(π/c), by unfold weight; positivity, ?_⟩
  intro n hn z hz
  have h : m ≤ √(1-z^2) := hmin hz
  apply integrated_error (by exact_mod_cast hn) (pos z hz) _ hc
  · have h₁ : c ≤ m*(2/π^2)/2 := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2/π^2)]
  · have h₂ : c ≤ m/4 := min_le_right _ _
    linarith
  · exact sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg z]⟩

end JointExpansions.AN14.Decay
