import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryVertical
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.AiryIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open MeasureTheory Complex Filter Set
open scoped Topology
namespace JointExpansions.AN15.Airy

private lemma root_sq (z : ℂ) : z.sqrt ^ 2 = z := by
  rw [Complex.sqrt, ← cpow_mul_nat]
  norm_num

theorem sqrt_re_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < z.sqrt.re := by
  rw [Complex.sqrt, cpow_inv_two_re, Real.sqrt_pos]
  have hn := norm_nonneg z
  rcases mem_slitPlane_iff.mp hz with h | h
  · linarith
  · have he := Complex.sq_norm z
    rw [normSq_apply] at he
    by_contra! hc
    nlinarith [sq_pos_of_ne_zero h]

theorem verticalMoment_integrable (a : ℂ) (ha : 0 < a.re) (k : ℕ) (hk : k ≤ 1) :
    Integrable (verticalMoment a k) := by
  have hi := ((integrable_exp_neg_mul_sq ha).const_mul (1 + ‖a‖)).add
    (integrable_mul_exp_neg_mul_sq ha).abs
  refine hi.mono' (show Continuous (verticalMoment a k) by unfold verticalMoment; fun_prop).aestronglyMeasurable ?_
  refine Eventually.of_forall fun s => ?_
  have he : (-a * (s : ℂ)^2 - I * (s : ℂ)^3 / 3).re = -a.re * s^2 := by
    rw [← ofReal_pow, ← ofReal_pow, div_eq_mul_inv]
    simp [-ofReal_pow]
  have ht : ‖a + s * I‖ ≤ ‖a‖ + |s| := by
    simpa using norm_add_le a (s * I)
  simp only [verticalMoment, norm_mul, norm_pow, norm_neg, norm_exp, he, Pi.add_apply,
    abs_mul, abs_of_pos (Real.exp_pos _), ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  interval_cases k <;> simp <;> linarith [norm_nonneg a, abs_nonneg s]

private lemma join_bound (z : ℂ) {x y R : ℝ} (hx : 0 ≤ x) (hxr : x ≤ R)
    (hy : |y| = R) (hl : 2 * (2 * ‖z‖ + 1) ≤ x * R) :
    ‖kernel (x + y * I) z‖ ≤ Real.exp (-R) := by
  have ht : ‖(x : ℂ) + y * I‖ ≤ 2 * R := by
    refine (norm_add_le _ _).trans ?_
    simp [abs_of_nonneg hx, hy]
    linarith
  have hc : ((((x : ℂ) + y * I)^3) / 3).re = x^3 / 3 - x * R^2 := by
    rw [← hy, sq_abs]
    simp [pow_succ, div_eq_mul_inv]
    ring
  have hm := (neg_le_abs (z * (x + y * I)).re).trans
    ((abs_re_le_norm _).trans (show ‖z * (x + y * I)‖ ≤ ‖z‖ * (2*R) by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)))
  rw [kernel, norm_exp, sub_re, hc, Real.exp_le_exp]
  have hr := hx.trans hxr
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxr 2) hx
  nlinarith [mul_le_mul_of_nonneg_right hl hr, mul_nonneg hx (sq_nonneg R)]

theorem horizontalJoin_tendsto (z : ℂ) (hz : z ∈ slitPlane) (k : ℕ) (hk : k ≤ 1)
    (b : ℝ) (hb : b = 1 ∨ b = -1) : Tendsto (horizontalJoin z k b) atTop (𝓝 0) := by
  have ha := sqrt_re_pos hz
  have h3 : 1 ≤ Real.sqrt 3 := by norm_num
  have hd := (tendsto_id (α := ℝ)).atTop_div_const (show 0 < Real.sqrt 3 by positivity)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun R : ℝ => 2 * (R^2 * Real.exp (-R))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hd.eventually (eventually_ge_atTop z.sqrt.re),
      eventually_ge_atTop (2 * (2 * ‖z‖ + 1) / z.sqrt.re)] with R hr hdR hl
    change z.sqrt.re ≤ R / Real.sqrt 3 at hdR
    have hr0 : 0 ≤ R := by linarith
    have hu := div_le_self hr0 h3
    unfold horizontalJoin
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * R * Real.exp (-R)) ?_).trans ?_
    · intro x hx
      rw [uIoc_of_le hdR] at hx
      have hx0 := ha.le.trans hx.1.le
      have hxR := hx.2.trans hu
      have hy : |b * R| = R := by rcases hb with rfl | rfl <;> simp [abs_of_nonneg hr0]
      have ht : ‖(x : ℂ) + ↑(b * R) * I‖ ≤ 2 * R := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hx0, norm_mul, norm_real, Real.norm_eq_abs, hy, norm_I, mul_one]
        linarith
      rw [norm_mul, norm_pow, norm_neg]
      refine mul_le_mul ?_ (join_bound z hx0 hxR hy ?_) (norm_nonneg _) (by positivity)
      · interval_cases k <;> simp only [pow_zero, pow_one] <;> linarith
      · rw [mul_comm x]
        exact ((div_le_iff₀ ha).mp hl).trans (mul_le_mul_of_nonneg_left hx.1.le hr0)
    · rw [abs_of_nonneg (sub_nonneg.mpr hdR)]
      calc
        _ ≤ 2 * R * Real.exp (-R) * R := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
  · simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul 2

private def radius (R : ℝ) := 2 * R / Real.sqrt 3

private lemma endpoint (R : ℝ) (u : ℂ) (b : ℝ)
    (h : u = uPlus ∧ b = 1 ∨ u = uMinus ∧ b = -1) :
    ↑(radius R) * u = (↑(R / Real.sqrt 3) : ℂ) + ↑(b * R) * I := by
  have hp : uPlus = ↑((1 : ℝ) / 2) + ↑(Real.sqrt 3 / 2) * I := by
    rw [uPlus, show I * (Real.pi : ℂ) / 3 = ↑(Real.pi / 3) * I by push_cast; ring,
      exp_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hm : uMinus = ↑((1 : ℝ) / 2) - ↑(Real.sqrt 3 / 2) * I := by
    rw [uMinus, show -I * (Real.pi : ℂ) / 3 = ↑(-(Real.pi / 3)) * I by push_cast; ring,
      exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  have hn : (↑(Real.sqrt 3) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [radius, hp, hm] <;>
    push_cast <;> field_simp
  ring

private lemma phase (z : ℂ) (s : ℝ) :
    kernel (z.sqrt + s * I) z =
      exp (-2 * z.sqrt ^ 3 / 3) * exp (-z.sqrt * (s : ℂ)^2 - I * (s : ℂ)^3 / 3) := by
  rw [kernel, ← exp_add]
  congr 1
  conv_lhs => rhs; lhs; rw [← root_sq z]
  ring_nf
  simp [I_sq, I_pow_three]
  ring

private lemma radial_ftc {z : ℂ} {k : ℕ} {F : ℂ → ℂ}
    (hF : ∀ t, HasDerivAt F ((-t)^k * kernel t z) t) (u : ℂ) (r : ℝ) :
    (∫ x in (0 : ℝ)..r, rayMoment u k z x) = F (r * u) - F 0 := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => F (y * u)) (rayMoment u k z x) x := by
    have ht : HasDerivAt (fun y : ℝ => (y : ℂ) * u) u x := by
      simpa using (ofRealCLM.hasDerivAt (x := x)).mul_const u
    simpa only [Function.comp_def, smul_eq_mul, rayMoment, mul_assoc] using
      (hF (x * u)).scomp x ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (rayMoment u k z) by unfold rayMoment kernel; fun_prop).intervalIntegrable _ _)]
  simp

private lemma join_ftc {z : ℂ} {k : ℕ} {F : ℂ → ℂ}
    (hF : ∀ t, HasDerivAt F ((-t)^k * kernel t z) t) (b R : ℝ) :
    horizontalJoin z k b R = F (↑(R / Real.sqrt 3) + ↑(b * R) * I) -
      F (↑z.sqrt.re + ↑(b * R) * I) := by
  unfold horizontalJoin
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => F (x + ↑(b * R) * I)) ?_ ?_
  · intro x _
    exact ((hF (x + ↑(b * R) * I)).comp (x : ℂ)
      ((hasDerivAt_id' (x : ℂ)).add_const (↑(b * R) * I)) |>.comp_ofReal |>.congr_deriv
        (mul_one _))
  · apply Continuous.intervalIntegrable
    unfold kernel
    fun_prop

private lemma vertical_ftc {z : ℂ} {k : ℕ} {F : ℂ → ℂ}
    (hF : ∀ t, HasDerivAt F ((-t)^k * kernel t z) t) (R : ℝ) :
    I * exp (-2 * z.sqrt ^ 3 / 3) *
      (∫ s in (-R - z.sqrt.im)..(R - z.sqrt.im), verticalMoment z.sqrt k s) =
      F (↑z.sqrt.re + R * I) - F (↑z.sqrt.re + ↑(-R) * I) := by
  have he (y : ℝ) : z.sqrt + ↑(y - z.sqrt.im) * I = ↑z.sqrt.re + y * I := by
    rw [ofReal_sub, sub_mul, ← add_sub_assoc, sub_eq_iff_eq_add,
      add_right_comm (↑z.sqrt.re : ℂ), re_add_im]
  have hd (s : ℝ) : HasDerivAt (fun x : ℝ => F (z.sqrt + x * I))
      (I * exp (-2 * z.sqrt ^ 3 / 3) * verticalMoment z.sqrt k s) s := by
    have ht : HasDerivAt (fun x : ℝ => z.sqrt + x * I) I s := by
      simpa using ((ofRealCLM.hasDerivAt (x := s)).mul_const I).const_add z.sqrt
    refine ((hF (z.sqrt + s * I)).scomp s ht).congr_deriv ?_
    rw [smul_eq_mul, phase, verticalMoment]
    ring
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (by
      apply Continuous.intervalIntegrable
      unfold verticalMoment
      fun_prop), he, he]

private lemma finite_contour (z : ℂ) (k : ℕ) (R : ℝ) :
    (∫ x in (0 : ℝ)..radius R, rayMoment uPlus k z x) -
    (∫ x in (0 : ℝ)..radius R, rayMoment uMinus k z x) -
    horizontalJoin z k 1 R + horizontalJoin z k (-1) R =
    I * exp (-2 * z.sqrt ^ 3 / 3) *
      (∫ s in (-R - z.sqrt.im)..(R - z.sqrt.im), verticalMoment z.sqrt k s) := by
  have hd : Differentiable ℂ (fun t => (-t)^k * kernel t z) := by
    unfold kernel
    fun_prop
  obtain ⟨F,h⟩ := hd.isExactOn_univ
  have hF : ∀ t, HasDerivAt F ((-t)^k * kernel t z) t := fun t => h t (mem_univ _)
  rw [radial_ftc hF, radial_ftc hF, join_ftc hF, join_ftc hF, vertical_ftc hF,
    endpoint R uPlus 1 (.inl ⟨rfl,rfl⟩), endpoint R uMinus (-1) (.inr ⟨rfl,rfl⟩),
    one_mul, neg_one_mul]
  abel

theorem Ai_vertical (z : ℂ) (hz : z ∈ slitPlane) (k : ℕ) (hk : k ≤ 1) :
    iteratedDeriv k Ai z = exp (-2 * z.sqrt ^ 3 / 3) / (2 * Real.pi) *
      ∫ s : ℝ, verticalMoment z.sqrt k s := by
  have hr : Tendsto radius atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop (c * Real.sqrt 3 / 2)] with R hR
    exact (le_div_iff₀ (by positivity : 0 < Real.sqrt 3)).2 (by linarith)
  have hl : Tendsto (fun R : ℝ => -R - z.sqrt.im) atTop atBot := by
    apply tendsto_atBot.2
    intro c
    filter_upwards [eventually_ge_atTop (-c - z.sqrt.im)] with R hR
    linarith
  have hu : Tendsto (fun R : ℝ => R - z.sqrt.im) atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop (c + z.sqrt.im)] with R hR
    linarith
  have hp := rayMoment_integrable uPlus (.inl rfl) k z
  have hm := rayMoment_integrable uMinus (.inr rfl) k z
  have hjoin := horizontalJoin_tendsto z hz k hk
  have hleft := (((intervalIntegral_tendsto_integral_Ioi 0 hp hr).sub
    (intervalIntegral_tendsto_integral_Ioi 0 hm hr)).sub
    (hjoin 1 (.inl rfl))).add (hjoin (-1) (.inr rfl))
  have hright := (intervalIntegral_tendsto_integral
    (verticalMoment_integrable _ (sqrt_re_pos hz) k hk) hl hu).const_mul
      (I * exp (-2 * z.sqrt ^ 3 / 3))
  have he := tendsto_nhds_unique (hleft.congr (finite_contour z k)) hright
  rw [sub_zero, add_zero] at he
  rw [iteratedDeriv_Ai, contourMoment, integral_sub hp hm, he]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end JointExpansions.AN15.Airy
