import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C03_QUADRATIC_STATIONARY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.FourierMoments
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.FresnelMultiplier
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Complex MeasureTheory
open scoped Real ContDiff
namespace JointExpansions.AN15
open JointExpansions.AN19

private def remExp (z : ℂ) (n : ℕ) (t : ℝ) :=
  exp (z * t) - ∑ j ∈ Finset.range n, (z * t) ^ j / j.factorial

private lemma remDeriv (z : ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (remExp z (n+1)) (remExp z n t * z) t := by
  have dz : HasDerivAt (fun x : ℝ => z * (x : ℂ)) z t := by
    simpa using ((hasDerivAt_id' t).ofReal_comp.const_mul z)
  have ds (j : ℕ) : HasDerivAt (fun x : ℝ => (z * x) ^ (j+1) / (j+1).factorial)
      ((z * t) ^ j / j.factorial * z) t := by
    convert ((dz.pow (j+1)).div_const ((j+1).factorial : ℂ)) using 1
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have h : ((j+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    field_simp
  unfold remExp
  simp only [Finset.sum_range_succ' (fun j => (z * (_ : ℝ)) ^ j / j.factorial) n,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_mul, Finset.sum_mul]
  exact dz.cexp.sub ((HasDerivAt.fun_sum (u := Finset.range n) (fun j _ => ds j)).add_const 1)

private lemma sharp (z : ℂ) (hz : z.re = 0) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖remExp z n t‖ ≤ ‖z‖ ^ n * t ^ n / n.factorial := by
  induction n generalizing t with
  | zero => simp [remExp, norm_exp, mul_re, hz]
  | succ n ih =>
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := remExp z (n+1)) (a := 0) (b := t)
      (B := fun x => ‖z‖ ^ (n+1) * x ^ (n+1) / (n+1).factorial)
      (B' := fun x => ‖z‖ ^ n * x ^ n / n.factorial * ‖z‖)
      (fun x _ => (remDeriv z n x).continuousAt.continuousWithinAt)
      (fun x _ => (remDeriv z n x).hasDerivWithinAt) ?_ ?_ ?_ ⟨ht, le_rfl⟩
    · simp [remExp, Finset.sum_range_succ']
    · intro x
      convert (((hasDerivAt_id' x).pow (n+1)).const_mul (‖z‖ ^ (n+1))).div_const
        ((n+1).factorial : ℝ) using 1
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have h : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    · intro x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ih x hx.1) (norm_nonneg _)

variable {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (l : ℝ)

private def phaseArg (x : E d) : ℂ :=
  -I * ↑(dot x ((H⁻¹).toEuclideanLin x)) / (2 * l)

private def rate : ℝ :=
  ‖(H⁻¹).toEuclideanLin.toContinuousLinearMap‖ / (2 * l)

private lemma argReal (x : E d) : (phaseArg H l x).re = 0 := by
  simp [phaseArg, div_re]

private lemma argBound (hl : 0 < l) (x : E d) :
    ‖phaseArg H l x‖ ≤ rate H l * ‖x‖ ^ 2 := by
  let A := (H⁻¹).toEuclideanLin.toContinuousLinearMap
  simp only [phaseArg, norm_div, norm_mul, norm_neg, norm_I, one_mul, norm_real,
    Real.norm_eq_abs, abs_of_pos hl, Complex.norm_ofNat]
  calc
    _ ≤ (‖x‖ * (‖A‖ * ‖x‖)) / (2 * l) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (abs_real_inner_le_norm x (A x)).trans
        (mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _))
    _ = _ := by unfold rate A; ring

private lemma coords (x : E d) :
    dot x (H.toEuclideanLin x) = ∑ r, ∑ s, H r s * x r * x s := by
  rw [dot, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [RCLike.inner_apply]
  change (∑ s, H r s * x s) * x r = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

private lemma termEq (x : E d) (j : ℕ) :
    phaseArg H l x ^ j / j.factorial =
    (I / 2) ^ j / (j.factorial * (l : ℂ) ^ j) *
      (↑(-(∑ r, ∑ s, H⁻¹ r s * x r * x s)) : ℂ) ^ j := by
  rw [phaseArg, coords, ofReal_neg]
  rw [show ∀ q : ℂ, -I * q = I * -q from fun q => by ring]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

private lemma weightBound (hl : 0 < l) (x : E d) (j : ℕ) (v : ℂ) :
    ‖phaseArg H l x‖ ^ j / j.factorial * ‖v‖ ≤
      rate H l ^ j / j.factorial * (‖x‖ ^ (2*j) * ‖v‖) := by
  calc
    _ ≤ (rate H l * ‖x‖ ^ 2) ^ j / j.factorial * ‖v‖ := by
      gcongr
      exact argBound H l hl x
    _ = _ := by rw [mul_pow, pow_mul]; ring

theorem quadraticStationary : Expected.quadraticStationary := by
  intro d H h hd b hb hc N _ l hl
  let z := phaseArg H l
  let P := fun (j : ℕ) (x : E d) => z x ^ j / j.factorial * fourier b x
  let F := fun x => fourier b x * exp (z x)
  let C := ((2 * (π : ℂ)) ^ d)⁻¹
  have cz : Continuous z := by unfold z phaseArg dot; fun_prop
  have cf : Continuous (fourier b) := by
    obtain ⟨g, hg⟩ := (FourierScale.schwartz (hc.toSchwartzMap hb)).1
    change ⇑g = fourier b at hg
    rw [← hg]
    exact g.continuous
  have major (j : ℕ) := (FourierMoments.absoluteMoment b hb hc (2*j)).const_mul
    (rate H l ^ j / j.factorial)
  have ip (j : ℕ) : Integrable (P j) := by
    apply (major j).mono' (Continuous.aestronglyMeasurable (by unfold P; fun_prop))
    filter_upwards with x
    simp only [P, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    exact weightBound H l hl x j _
  have iF : Integrable F := by
    apply (FourierMoments.absoluteMoment b hb hc 0).mono'
      (Continuous.aestronglyMeasurable (by unfold F; fun_prop))
    filter_upwards with x
    simp [F, norm_exp, z, argReal]
  refine ⟨C * ∫ x, F x - ∑ j ∈ Finset.range N, P j x, ?_, ?_⟩
  · rw [fresnelMultiplier H h hd b hb hc l hl,
      integral_sub iF (integrable_finsetSum _ (fun j _ => ip j)),
      integral_finsetSum _ (fun j _ => ip j), mul_sub]
    congr 1
    symm
    rw [← eq_sub_iff_add_eq]
    change _ = C * (∫ x, F x) - (C * (∫ x, F x) - _)
    rw [sub_sub_cancel]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [FourierMoments.coefficient H (Matrix.isHermitian_iff_isSymm.mp h)
      (isUnit_iff_ne_zero.mpr hd) b hb hc j]
    simp only [P, z, termEq, mul_assoc, integral_const_mul]
    unfold C
    ring
  · rw [norm_mul]
    have bound := norm_integral_le_of_norm_le (f := fun x => F x - ∑ j ∈ Finset.range N, P j x)
      (major N) (by
        filter_upwards with x
        have a := sharp (z x) (argReal H l x) N 1 zero_le_one
        simp only [remExp, ofReal_one, mul_one, one_pow] at a
        unfold F P
        rw [← Finset.sum_mul, mul_comm (fourier b x), ← sub_mul, norm_mul]
        exact (mul_le_mul_of_nonneg_right a (norm_nonneg _)).trans (weightBound H l hl x N _))
    refine (mul_le_mul_of_nonneg_left bound (norm_nonneg C)).trans_eq ?_
    rw [integral_const_mul]
    simp only [C, norm_inv, norm_pow, norm_mul, Complex.norm_ofNat, norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, rate, div_pow, mul_pow]
    ring

end JointExpansions.AN15
