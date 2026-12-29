import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.FarHankel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.FarK
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_BESSEL_FIRST
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_BESSEL_SECOND
import Batteries.Tactic.OpenPrivate

open Complex Filter
open scoped Real Topology ComplexConjugate
noncomputable section
namespace JointExpansions.AN14
open private Joint Joint.ord regular jJoint yJoint kJoint realFirst from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderRemoval

private lemma rotateI (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    besselI ν (-I*x) = exp (-(I*π*ν/2)) * besselJ ν x := by
  rw [(cylinder_expansion ν x (ofReal_mem_slitPlane.mpr hx)).1, besselI]
  have hc : cylinderCore 1 ν (-I*x) = cylinderCore (-1) ν x := by
    unfold cylinderCore
    rw [show (1:ℂ) * (-I*x/2)^2 = -1 * ((x:ℂ)/2)^2 by
      rw [mul_div_assoc, mul_pow, neg_sq, I_sq, one_mul]]
  rw [hc, ← mul_assoc]
  congr 1
  have h : (0:ℝ) < x/2 := by positivity
  rw [mul_div_assoc, ← ofReal_ofNat, ← ofReal_div,
    cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr h.ne')),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr h.ne'), log_mul_ofReal _ h _ (neg_ne_zero.mpr I_ne_zero),
    log_neg_I, ← ofReal_log h.le, ← exp_add]
  congr 1
  push_cast
  ring

theorem besselK_hankel : Specs.besselK_hankel := by
  intro ν x hx
  have hs := ofReal_mem_slitPlane.mpr hx
  have hz : -I*x ∈ slitPlane := by
    right
    simp [hx.ne']
  have hl := (Joint.ord kJoint hz).continuous.continuousAt (x := ν)
  have hr : ContinuousAt (fun w : ℂ => (π : ℂ)*I/2 * exp (I*π*w/2) * hankelH1 w x) ν := by
    have hj := (Joint.ord jJoint hs).continuous
    have hy := (Joint.ord yJoint hs).continuous
    unfold hankelH1
    fun_prop
  apply tendsto_nhds_unique_of_eventuallyEq
    (hl.tendsto.mono_left (nhdsWithin_le_nhds (s := {ν}ᶜ)))
    (hr.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [regular ν] with w hw
  have he : exp (-(I*π*w/2)) =
      exp (I*π*w/2) * (cos (π*w) - sin (π*w)*I) := by
    rw [show cos (π*w) - sin (π*w)*I = exp (-(π*w)*I) by
      rw [exp_mul_I, cos_neg, sin_neg]; ring, ← exp_add]
    congr 1
    ring
  simp only [besselK, hankelH1, besselY, orderQuot, if_neg hw, kNum, yNum,
    rotateI _ hx, mul_neg, neg_div, neg_neg, he]
  field_simp
  unfold orderSin
  ring_nf
  simp [I_sq]
  <;> ring

private lemma rotatedRoot {x : ℝ} (hx : 0 < x) :
    ((π : ℂ) / (2*(-I*x))) ^ (1/2 : ℂ) =
      (π : ℂ)/2 * (Real.sqrt (2/(π*x)) : ℂ) * exp (π/4*I) := by
  have h : 0 < π/(2*x) := by positivity
  have he : (π : ℂ) / (2*(-I*x)) = ↑(π/(2*x)) * I := by
    push_cast
    have hn := ofReal_ne_zero.mpr hx.ne'
    have hi := I_ne_zero
    field_simp
    <;> simp [I_sq]
  have hr : Real.sqrt (π/(2*x)) = π/2 * Real.sqrt (2/(π*x)) := by
    rw [← Real.sqrt_sq (show 0 ≤ π/2 by positivity), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
    <;> ring
  rw [he, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr h.ne') I_ne_zero),
    log_ofReal_mul h I_ne_zero, log_I, ← ofReal_ofNat, ← ofReal_div, ← ofReal_mul, ← hr,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos h, ofReal_exp, ← exp_add]
  push_cast
  congr 1
  ring

private lemma rotatedFactor (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ((π : ℂ) / (2*(-I*x))) ^ (1/2 : ℂ) * exp (-(-I*x)) =
      (π : ℂ)*I/2 * exp (I*π*ν/2) *
        ((Real.sqrt (2/(π*x)) : ℂ) * exp (I * ↑(x - π*ν/2 - π/4))) := by
  have he : exp (π/4*I) * exp (-(-I*x)) =
      I * exp (I*π*ν/2) * exp (I * ↑(x - π*ν/2 - π/4)) := by
    nth_rw 3 [← exp_pi_div_two_mul_I]
    rw [← exp_add, ← exp_add, ← exp_add]
    push_cast
    congr 1
    ring
  rw [rotatedRoot hx, mul_assoc, he]
  ring

theorem hankelH1_far : Specs.hankelH1_far := by
  intro a b N hN
  obtain ⟨C,R,hC,hR,h⟩ := besselK_far a b (π/2) (by positivity)
    (by linarith [Real.pi_pos]) N hN
  refine ⟨C,R,hC,hR,?_⟩
  intro ν hν x hx
  have hp := hR.trans_le hx
  have hn : ‖-I*x‖ = x := by simp [Real.norm_of_nonneg hp.le]
  have ha : |(-I*x).arg| ≤ π - π/2 := by
    rw [mul_comm, arg_real_mul _ hp, arg_neg_I, abs_neg, abs_of_pos (by positivity)]
    linarith
  obtain ⟨r,hr,he⟩ := h ν hν (-I*x) (by rw [hn]; exact hx) ha
  rw [hn] at hr
  refine ⟨r,hr,?_⟩
  dsimp only
  have ht (k : ℕ) : (farA ν k : ℂ) / (-I*x)^k = I^k * (farA ν k : ℂ) / (x : ℂ)^k := by
    rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv _ ((-I)^k), ← inv_pow,
      show (-I)⁻¹ = I by simp, mul_comm]
  rw [besselK_hankel _ _ hp, rotatedFactor ν hp] at he
  simp_rw [ht] at he
  rw [mul_assoc ((π:ℂ)*I/2 * exp _)] at he
  have hc : (π:ℂ)*I/2 * exp (I*π*ν/2) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero)
      two_ne_zero) (exp_ne_zero _)
  have hh := mul_left_cancel₀ hc he
  refine ⟨hh, ?_⟩
  rw [← hh, hankelH1]
  have hj := conj_eq_iff_im.mp (realFirst ν x hp).1
  have hy := conj_eq_iff_im.mp (second_real ν x hp).1
  constructor <;> apply Complex.ext <;> simp [hj,hy]

end JointExpansions.AN14
