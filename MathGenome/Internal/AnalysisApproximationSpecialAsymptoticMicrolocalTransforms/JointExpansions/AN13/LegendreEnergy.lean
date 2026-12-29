import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.JacobiDegree
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.LegendreNorm
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.LegendreEnergy
import Mathlib.Tactic.Module

noncomputable section
open Set Polynomial MeasureTheory
namespace JointExpansions.AN13
open Specs.JointExpansions.AN13 (legendreL)

private def flux (p : ℝ[X]) := (1 - X^2) * derivative p
private def op (p : ℝ[X]) := -derivative (flux p)

private lemma pc (p : ℝ[X]) : Continuous (fun x => p.eval x) :=
  continuous_iff_continuousAt.mpr fun x => (p.hasDerivAt x).continuousAt

private lemma green {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℝ[X]) (f d l : ℝ → E)
    (hf : ContinuousOn f (Icc (-1) 1)) (hd : ContinuousOn d (Icc (-1) 1))
    (hl : ContinuousOn l (Icc (-1) 1))
    (hf' : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (d x) x)
    (hd' : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun t => (1-t^2) • d t) (-l x) x) :
    (∫ x in (-1 : ℝ)..1, p.eval x • l x) = ∫ x in (-1 : ℝ)..1, (op p).eval x • f x := by
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  have hi := ((pc p).continuousOn.smul hl).intervalIntegrable_of_Icc (μ := volume) hab
  have hj := ((pc (op p)).continuousOn.smul hf).intervalIntegrable_of_Icc (μ := volume) hab
  apply sub_eq_zero.mp
  refine (intervalIntegral.integral_sub hi hj).symm.trans ?_
  let W := fun t => (flux p).eval t • f t - p.eval t • ((1-t^2) • d t)
  have hw : ContinuousOn W (Icc (-1) 1) :=
    ((pc _).continuousOn.smul hf).sub ((pc _).continuousOn.smul
      ((show Continuous (fun t : ℝ => 1-t^2) by fun_prop).continuousOn.smul hd))
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hw ?_ (hi.sub hj)).trans
    (by norm_num [W, flux])
  intro x hx
  convert (((flux p).hasDerivAt x).smul (hf' x hx)).sub
    ((p.hasDerivAt x).smul (hd' x hx)) using 1
  change p.eval x • l x - (op p).eval x • f x = _
  simp only [op, eval_neg, neg_smul, smul_neg]
  rw [show (flux p).eval x = (1-x^2) * (derivative p).eval x by simp [flux]]
  module

private lemma symmOp (p q : ℝ[X]) :
    (∫ x in (-1 : ℝ)..1, p.eval x * (op q).eval x) =
    ∫ x in (-1 : ℝ)..1, (op p).eval x * q.eval x := by
  refine green p (fun x => q.eval x) (fun x => (derivative q).eval x)
    (fun x => (op q).eval x) (pc _).continuousOn (pc _).continuousOn (pc _).continuousOn
    (fun x _ => q.hasDerivAt x) ?_
  intro x _
  simpa [op, flux, smul_eq_mul] using (flux q).hasDerivAt x

private lemma opCoeff (p : ℝ[X]) (m : ℕ) :
    (op p).coeff m = (m:ℝ)*(m+1)*p.coeff m - (m+2:ℝ)*(m+1)*p.coeff (m+2) := by
  unfold op flux
  rw [coeff_neg, coeff_derivative, sub_mul, one_mul, coeff_sub, coeff_derivative]
  cases m with
  | zero => norm_num [coeff_X_pow_mul', coeff_derivative, mul_comm]
  | succ k =>
    rw [show k.succ + 1 = k + 2 by omega, coeff_X_pow_mul, coeff_derivative]
    push_cast
    ring

private lemma orth (n : ℕ) (q : ℝ[X]) (hq : q.degree < n) :
    (∫ x in (-1 : ℝ)..1, q.eval x * (legendre n).eval x) = 0 := by
  refine Eq.trans ?_ (jacobiOrthogonal 0 0 n (by norm_num) (by norm_num) q hq)
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro x hx
  simp [jacobiWeight, Specs.JointExpansions.AN13.jacobiWeight, hx.1, hx.2]
  exact Or.inl rfl

theorem legendreEigen (n : ℕ) :
    -derivative ((1 - X^2) * derivative (legendre n)) =
      C ((n:ℝ) * (n+1)) * legendre n := by
  let p := legendre n
  let a := (n:ℝ)*(n+1)
  let q := op p - C a * p
  have ht (m : ℕ) (h : n < m) : p.coeff m = 0 :=
    coeff_eq_zero_of_natDegree_lt ((jacobiDegreeLe 0 0 n).trans_lt h)
  have hq : q.degree < n := by
    apply (degree_lt_iff_coeff_zero _ _).mpr
    intro m hm
    unfold q
    rw [coeff_sub, opCoeff, coeff_C_mul, ht (m+2) (by omega)]
    rcases hm.eq_or_lt with rfl | h
    · simp [a]
    · simp [ht m h]
  have ho : (op q).degree < n := by
    have hz := (degree_lt_iff_coeff_zero _ _).mp hq
    apply (degree_lt_iff_coeff_zero _ _).mpr
    intro m hm
    simp [opCoeff, hz m hm, hz (m+2) (by omega)]
  have hzero : (∫ x in (-1 : ℝ)..1, q.eval x * q.eval x) = 0 := by
    calc
      _ = ∫ x in (-1 : ℝ)..1, q.eval x * (op p).eval x - a * (q.eval x * p.eval x) := by
        apply intervalIntegral.integral_congr
        intro x _
        simp only [q, eval_sub, eval_mul, eval_C]
        ring
      _ = 0 := by
        rw [intervalIntegral.integral_sub (f := fun x => q.eval x * (op p).eval x) (g := fun x => a * (q.eval x * p.eval x)) (((pc q).mul (pc (op p))).intervalIntegrable _ _)
          ((continuous_const.mul ((pc q).mul (pc p))).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, symmOp]
        unfold p
        rw [orth n _ ho, orth n _ hq]
        ring
  apply sub_eq_zero.mp
  apply q.eq_of_infinite_eval_eq
  refine (Ioo_infinite (by norm_num : (-1:ℝ) < 1)).mono ?_
  intro x hx
  change q.eval x = (0 : ℝ[X]).eval x
  rw [eval_zero]
  by_contra hn
  exact (intervalIntegral.integral_pos (by norm_num : (-1:ℝ) < 1)
    ((pc q).mul (pc q)).continuousOn (fun y _ => mul_self_nonneg _)
    ⟨x, Ioo_subset_Icc_self hx, mul_self_pos.mpr hn⟩).ne' hzero

theorem legendreTransfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (f : ℝ → E) (hf : ContDiffOn ℝ 2 f (Icc (-1) 1)) :
    (∫ x in (-1 : ℝ)..1, (legendre n).eval x • legendreL f x) =
      ((n:ℝ) * (n+1)) • ∫ x in (-1 : ℝ)..1, (legendre n).eval x • f x := by
  let s := Icc (-1 : ℝ) 1
  let d := derivWithin f s
  let g := fun t : ℝ => (1-t^2) • d t
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by norm_num)
  have hd : ContDiffOn ℝ 1 d s := hf.derivWithin hu le_rfl
  have hg : ContDiffOn ℝ 1 g s :=
    (show ContDiff ℝ 1 (fun t : ℝ => 1-t^2) by fun_prop).contDiffOn.smul hd
  have hl : ContinuousOn (legendreL f) s := (hg.continuousOn_derivWithin hu le_rfl).neg
  have mem (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : s ∈ nhds x :=
    Icc_mem_nhds hx.1 hx.2
  refine (green (legendre n) f d (legendreL f) hf.continuousOn hd.continuousOn hl ?_ ?_).trans ?_
  · intro x hx
    exact ((hf.differentiableOn (by decide) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
      (mem x hx)
  · intro x hx
    unfold legendreL
    rw [neg_neg]
    exact ((hg.differentiableOn (by decide) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
      (mem x hx)
  · simp only [op, flux, legendreEigen, eval_mul, eval_C, mul_smul, intervalIntegral.integral_smul]

private def energy (n : ℕ) (x : ℝ) :=
  (1-x^2) * ((derivative (legendre n)).eval x)^2 +
    (n:ℝ)*(n+1) * ((legendre n).eval x)^2

private lemma energyDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (energy n) (2*x*((derivative (legendre n)).eval x)^2) x := by
  have h := congrArg (fun p : ℝ[X] => p.eval x) (legendreEigen n)
  simp [derivative_mul, derivative_pow] at h
  convert ((((hasDerivAt_id' x).pow 2).const_sub 1).mul
    (((derivative (legendre n)).hasDerivAt x).pow 2)).add
      ((((legendre n).hasDerivAt x).pow 2).const_mul ((n:ℝ)*(n+1))) using 1
  · rfl
  norm_num [Pi.pow_apply]
  have hh := congrArg (fun z : ℝ => 2 * (derivative (legendre n)).eval x * z) h
  linarith only [hh]

theorem legendreBound (n : ℕ) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(legendre n).eval x| ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp [legendre, Specs.JointExpansions.AN13.legendre, Specs.JointExpansions.AN13.jacobi,
      Specs.JointExpansions.AN13.realBinom]
  have hd : Differentiable ℝ (energy n) := fun y => (energyDeriv n y).differentiableAt
  have he : energy n x ≤ (n:ℝ)*(n+1) := by
    rcases le_total 0 x with h | h
    · have hm : MonotoneOn (energy n) (Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn
          hd.differentiableOn ?_
        intro y hy
        rw [(energyDeriv n y).deriv]
        have hy0 : 0 ≤ y := (interior_subset hy).1
        positivity
      simpa [energy, legendreAtOne] using hm ⟨h,hx.2⟩ (by simp : (1:ℝ) ∈ Icc 0 1) hx.2
    · have hm : AntitoneOn (energy n) (Icc (-1) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd.continuous.continuousOn
          hd.differentiableOn ?_
        intro y hy
        rw [(energyDeriv n y).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (interior_subset hy).2) (sq_nonneg _)
      have hs : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      simpa [energy, legendreAtNegOne, hs] using
        hm (by norm_num : (-1:ℝ) ∈ Icc (-1) 0) ⟨hx.1,h⟩ hx.1
  have hw : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have hv : ((legendre n).eval x)^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)*(n+1) by positivity)
    rw [mul_one]
    exact (le_add_of_nonneg_left (mul_nonneg hw (sq_nonneg _))).trans he
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end JointExpansions.AN13
