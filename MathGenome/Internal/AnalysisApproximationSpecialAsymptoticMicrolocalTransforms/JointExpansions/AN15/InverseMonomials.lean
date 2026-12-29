import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.ContourData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.InverseMonomials
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Filter MeasureTheory Set Complex
open scoped Real Topology
namespace JointExpansions.AN15
open Watson
namespace Monomial

def kernel (s : ℂ) (n : ℕ) (w : ℂ) := exp (s * w) / w ^ (n+1)
def liftPt (r θ : ℝ) := (Real.log r : ℂ) + I * θ

lemma exp_lift {r : ℝ} (hr : 0 < r) (θ : ℝ) : exp (liftPt r θ) = point r θ := by
  rw [liftPt, exp_add, ← ofReal_exp, Real.exp_log hr]; rfl

lemma arcInt (s : ℂ) (n : ℕ) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    IntervalIntegrable (arcForm r (kernel s n)) volume a b := by
  apply Continuous.intervalIntegrable
  unfold arcForm kernel point direction
  have hn : ∀ t : ℝ, (r : ℂ) * exp (I * t) ≠ 0 :=
    fun t => mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
  fun_prop (disch := simp [hn])

lemma closed (s : ℂ) (n : ℕ) {L R : ℝ} (hL : 0 < L) (hR : L ≤ R) (a : ℝ)
    (hl : IntervalIntegrable (rayForm (-a) (kernel s n)) volume R L)
    (hu : IntervalIntegrable (rayForm a (kernel s n)) volume L R) :
    (∫ t in R..L, rayForm (-a) (kernel s n) t) +
    (∫ t in (-a)..a, arcForm L (kernel s n) t) +
    (∫ t in L..R, rayForm a (kernel s n) t) +
    (∫ t in a..(2*π-a), arcForm R (kernel s n) t) =
    2 * (π : ℂ) * I * (s ^ n / (n.factorial : ℂ)) := by
  have hr := hL.trans_le hR
  have hd : Differentiable ℂ (fun z => kernel s n (exp z) * exp z) := by
    unfold kernel
    fun_prop (disch := simp [exp_ne_zero])
  obtain ⟨G,hG⟩ := hd.isExactOn_univ
  have arc (r : ℝ) (hp : 0 < r) (x y : ℝ) :
      (∫ t in x..y, arcForm r (kernel s n) t) =
        G (liftPt r y) - G (liftPt r x) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => G (liftPt r t))
      _ (arcInt s n hp x y)
    intro t _
    have h : HasDerivAt (liftPt r) I t := by
      simpa only [ofReal_one, mul_one] using! ((hasDerivAt_id' t).ofReal_comp.const_mul I).const_add
        (Real.log r : ℂ)
    simpa [Function.comp_def, exp_lift hp, arcForm, mul_assoc, mul_comm, mul_left_comm]
      using (hG _ (mem_univ _)).comp t h
  have ray (θ x y : ℝ) (hp : 0 < x) (hq : 0 < y)
      (hi : IntervalIntegrable (rayForm θ (kernel s n)) volume x y) :
      (∫ t in x..y, rayForm θ (kernel s n) t) =
        G (liftPt y θ) - G (liftPt x θ) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => G (liftPt t θ)) _ hi
    intro t ht
    have ht' : 0 < t := (lt_min hp hq).trans_le ht.1
    have h : HasDerivAt (fun u => liftPt u θ) (t : ℂ)⁻¹ t := by
      simpa [liftPt] using (Real.hasDerivAt_log ht'.ne').ofReal_comp.add_const (I * θ)
    have hh := (hG _ (mem_univ _)).comp t h
    simp only [exp_lift ht'] at hh
    convert hh using 1 <;> try rfl
    unfold rayForm point
    have : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht'.ne'
    field_simp
  let D := fun z => G (z + 2 * (π : ℂ) * I) - G z
  have dD (z : ℂ) : HasDerivAt D 0 z := by
    simpa [D, Function.comp_def, exp_periodic _] using!
      ((hG _ (mem_univ _)).comp z ((hasDerivAt_id' z).add_const (2 * (π : ℂ) * I))).sub
        (hG z (mem_univ _))
  have shift (θ : ℝ) : liftPt R (2*π + θ) = liftPt R θ + 2 * (π : ℂ) * I := by
    unfold liftPt; push_cast; ring
  have hc := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul
    (c := 0) (f := fun z => exp (s*z)) hr n (by fun_prop)
  rw [iteratedDeriv_cexp_const_mul, circleIntegral] at hc
  have hc' : (∫ t in (0:ℝ)..2*π, arcForm R (kernel s n) t) =
      2 * (π : ℂ) * I * (s ^ n / (n.factorial : ℂ)) := by
    convert hc using 1
    · apply intervalIntegral.integral_congr
      intro t _
      simp only [arcForm, kernel, deriv_circleMap, smul_eq_mul, circleMap, zero_add,
        point, direction, sub_zero, mul_comm I (t : ℂ)]
      ring
    · simp [smul_eq_mul]; ring
  rw [ray _ _ _ hr hL hl, arc L hL, ray _ _ _ hL hr hu, arc R hr, ← hc', arc R hr,
    sub_eq_add_neg (2*π) a, shift, ← add_zero (2*π), shift]
  have H := is_const_of_deriv_eq_zero (fun z => (dD z).differentiableAt)
    (fun z => (dD z).deriv) (liftPt R (-a)) (liftPt R 0)
  unfold D at H
  linear_combination H

lemma dirNorm (θ : ℝ) : ‖direction θ‖ = 1 := by
  rw [direction, mul_comm, norm_exp_ofReal_mul_I]

lemma rate (s : ℂ) (θ : ℝ) :
    (s * direction θ).re = ‖s‖ * Real.cos (s.arg + θ) := by
  have he : s * direction θ = (‖s‖ : ℂ) * exp (((s.arg + θ : ℝ) : ℂ) * I) := by
    rw [ofReal_add, add_mul, exp_add, ← mul_assoc, norm_mul_exp_arg_mul_I, direction, mul_comm I]
  rw [he, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re]

lemma normK (s : ℂ) (n : ℕ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖kernel s n (point r θ)‖ =
    Real.exp ((s * direction θ).re * r) / r ^ (n+1) := by
  unfold kernel point
  rw [norm_div, norm_exp, norm_pow, norm_mul, dirNorm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, mul_left_comm s, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_comm r]

lemma rayInt (s : ℂ) (n : ℕ) {L θ : ℝ} (hL : 0 < L)
    (h : (s * direction θ).re < 0) :
    IntegrableOn (rayForm θ (kernel s n)) (Ioi L) := by
  apply Integrable.mono' ((integrableOn_exp_mul_Ioi h L).div_const (L ^ (n+1)))
  · unfold rayForm kernel point
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : L < t := ht
  rw [rayForm, norm_mul, dirNorm, mul_one, normK s n (hL.trans ht')]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    (pow_le_pow_left₀ hL.le ht'.le _)

lemma decay (s : ℂ) (n : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hneg : ∀ θ ∈ Icc a b, (s * direction θ).re < 0) :
    Tendsto (fun R : ℝ => ∫ t in a..b, arcForm R (kernel s n) t) atTop (𝓝 0) := by
  have hc : Continuous (fun θ => (s * direction θ).re) := by unfold direction; fun_prop
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.continuousOn
  have ht : Tendsto (fun R : ℝ => Real.exp ((s * direction x).re * R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (hneg x hx)).2 tendsto_id)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun R => Real.exp ((s * direction x).re * R) * |b-a|) atTop (𝓝 0)
      from by simpa using ht.mul_const |b-a|)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hp : 0 < R := by linarith
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro θ hθ
  rw [uIoc_of_le hab] at hθ
  have he : (s * direction θ).re ≤ (s * direction x).re := hm (show θ ∈ Icc a b from
    ⟨hθ.1.le,hθ.2⟩)
  have hn : ‖point R θ‖ = R := by
    rw [point, norm_mul, dirNorm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  rw [arcForm, norm_mul, normK s n hp, norm_mul, norm_I, one_mul, hn, pow_succ,
    ← div_div, div_mul_cancel₀ _ hp.ne']
  exact (div_le_self (Real.exp_pos _).le (one_le_pow₀ hR)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he hp.le))

end Monomial
open Monomial

theorem hasWatsonIntegral_monomial (β L : ℝ) (s : ℂ) (n : ℕ)
    (hβ : 0 < β) (hb : β < π / 2) (hL : 0 < L) (hs : s ≠ 0) (ha : |s.arg| < β) :
    HasWatsonIntegral β L (fun w => exp (s * w) / w ^ (n + 1))
      (2 * (π : ℂ) * I * (s ^ n / (n.factorial : ℂ))) := by
  let a := angle β
  have hab : a ≤ 2*π-a := by unfold a angle; linarith
  obtain ⟨ha₁,ha₂⟩ := abs_lt.mp ha
  have neg (θ : ℝ) (hθ : θ ∈ Icc a (2*π-a)) : (s * direction θ).re < 0 := by
    obtain ⟨h₁,h₂⟩ := hθ
    unfold a angle at h₁ h₂
    rw [rate]
    exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr hs)
      (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
  have hn : (s * direction (-a)).re < 0 := by
    have h := neg _ (right_mem_Icc.mpr hab)
    have he : direction (2*π-a) = direction (-a) := by
      unfold direction
      push_cast
      rw [show I * (2 * (π : ℂ) - a) = I * (-(a : ℂ)) + 2 * (π : ℂ) * I by ring,
        exp_periodic]
    rwa [he] at h
  have low := rayInt s n hL hn
  have up := rayInt s n hL (neg _ (left_mem_Icc.mpr hab))
  have hl (R : ℝ) (hR : L ≤ R) :
      IntervalIntegrable (rayForm (-a) (kernel s n)) volume R L :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2
      (low.mono_set Ioc_subset_Ioi_self)).symm
  have hu (R : ℝ) (hR : L ≤ R) :
      IntervalIntegrable (rayForm a (kernel s n)) volume L R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 (up.mono_set Ioc_subset_Ioi_self)
  have tl : Tendsto (fun R : ℝ => ∫ t in R..L, rayForm (-a) (kernel s n) t) atTop
      (𝓝 (-(∫ t in Ioi L, rayForm (-a) (kernel s n) t))) := by
    simp_rw [intervalIntegral.integral_symm L]
    exact (intervalIntegral_tendsto_integral_Ioi L low tendsto_id).neg
  have tu := intervalIntegral_tendsto_integral_Ioi L up tendsto_id
  refine ⟨hβ,hb,hL,hl,arcInt s n hL _ _,hu,_,_,tl,tu,?_⟩
  have ht := (((tl.add_const (∫ t in (-a)..a, arcForm L (kernel s n) t)).add tu).add
    (decay s n hab neg))
  rw [add_zero] at ht
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ht
  filter_upwards [eventually_ge_atTop L] with R hR
  exact (closed s n hL hR a (hl R hR) (hu R hR)).symm

end JointExpansions.AN15
