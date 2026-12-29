import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C05_BERNSTEIN
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.BernsteinShape
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.IntervalModulus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointExpansions.AN13
open Finset Set Polynomial
open private weight from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.BernsteinShape

private abbrev w (n : ℕ) (x : ℝ) (j : ℕ) := (bernsteinPolynomial ℝ n j).eval x
private lemma mass (n : ℕ) (x : ℝ) : ∑ j ∈ range (n+1), w n x j = 1 := by
  simpa [eval_finsetSum,w] using congrArg (eval x) (bernsteinPolynomial.sum ℝ n)

theorem bernsteinMean (n : ℕ) (hn : 1 ≤ n) (x : ℝ) : bernstein n id x = x := by
  have h := congrArg (eval x) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [eval_finsetSum, nsmul_eq_mul, eval_mul, eval_natCast, eval_X] at h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [bernstein, blend, id, smul_eq_mul, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_eq_iff hn'.ne', mul_comm x, ← h]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem bernsteinVariance (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    bernstein n (fun t => (t-x)^2) x = x*(1-x)/n := by
  have h := congrArg (eval x) (bernsteinPolynomial.variance ℝ n)
  simp only [eval_finsetSum, nsmul_eq_mul, eval_mul, eval_natCast, eval_X,
    eval_pow, eval_sub, eval_one] at h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply mul_right_cancel₀ (pow_ne_zero 2 hn'.ne')
  rw [show x*(1-x)/n * (n:ℝ)^2 = n*x*(1-x) by field_simp, ← h]
  unfold bernstein blend
  rw [Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul]
  field_simp
  ring

private lemma displacement (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (∑ j ∈ range (n+1), w n x j * |(j:ℝ)/n-x|) ≤ (1 / Real.sqrt n) / 2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (∑ j ∈ range (n+1), w n x j) * bernstein n (fun t => (t-x)^2) x := by
      simp only [bernstein, blend, smul_eq_mul]
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun j _ => weight n j hx
      · exact fun j _ => mul_nonneg (weight n j hx) (sq_nonneg _)
      · intro j _
        rw [mul_pow, sq_abs, sq (w n x j), mul_assoc]
    _ ≤ _ := by
      rw [mass, one_mul, bernsteinVariance n hn, div_pow, div_pow, Real.sq_sqrt hn'.le]
      field_simp
      nlinarith [sq_nonneg (2*x-1)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma errorBound (n : ℕ) (hn : 1 ≤ n) (f : ℝ → E) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (v : E) (g : ℝ → ℝ)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, ‖f t - f x - (t-x) • v‖ ≤ g t) :
    ‖bernstein n f x - f x‖ ≤ ∑ j ∈ range (n+1), w n x j * g ((j:ℝ)/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h : ∑ j ∈ range (n+1), w n x j * ((j:ℝ)/n-x) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, mass, one_mul]
    exact sub_eq_zero.mpr (bernsteinMean n hn x)
  have he : bernstein n f x - f x = ∑ j ∈ range (n+1),
      w n x j • (f ((j:ℝ)/n) - f x - ((j:ℝ)/n-x) • v) := by
    simp only [smul_sub, smul_smul, sum_sub_distrib, ← sum_smul, mass, one_smul, h,
      zero_smul, sub_zero]
    rfl
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  have hw : 0 ≤ w n x j := weight n j hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (hg _ ⟨by positivity, (div_le_one hn').mpr
    (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj))⟩) hw

theorem bernsteinUniform (n : ℕ) (hn : 1 ≤ n) (f : ℝ → E) (hf : ContinuousOn f (Icc 0 1)) :
    sSup ((fun x => ‖bernstein n f x - f x‖) '' Icc 0 1) ≤
      3/2 * intervalModulus 0 1 f (1 / Real.sqrt n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let d := 1 / Real.sqrt n
  have hd : 0 < d := by unfold d; positivity
  have hm := intervalModulus_nonneg f hf zero_le_one hd.le
  apply csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _)
  rintro _ ⟨x,hx,rfl⟩
  refine (errorBound n hn f x hx 0 (fun t =>
    (1 + |t-x| / d) * intervalModulus 0 1 f d) ?_).trans ?_
  · intro t ht
    simpa using norm_sub_le_intervalModulus_mul zero_lt_one f hf hd ht hx
  simp only [← mul_assoc, ← Finset.sum_mul, mul_add, mul_one, ← mul_div_assoc,
    sum_add_distrib, ← Finset.sum_div, mass]
  apply mul_le_mul_of_nonneg_right _ hm
  have h : (∑ j ∈ range (n+1), w n x j * |(j:ℝ)/n-x|) / d ≤ 1/2 :=
    (div_le_iff₀ hd).mpr (by rw [one_div_mul_eq_div]; exact displacement n hn x hx)
  linarith

variable [CompleteSpace E]
open intervalIntegral

private lemma integralBound (x y M : ℝ) (hM : 0 ≤ M) (F : ℝ → E)
    (hF : ∀ t ∈ uIcc x y, ‖F t‖ ≤ M) :
    ‖∫ t in x..y, (y-t) • F t‖ ≤ M/2 * (y-x)^2 := by
  let s : ℝ := if x ≤ y then 1 else -1
  have hs : |s| = 1 := by unfold s; split <;> norm_num
  have hb : ∀ t ∈ uIcc x y, |y-t| = (y-t)*s := by
    intro t ht
    unfold s
    split
    next h => rw [uIcc_of_le h] at ht; rw [abs_of_nonneg (sub_nonneg.mpr ht.2), mul_one]
    next h => rw [uIcc_of_ge (le_of_not_ge h)] at ht
              rw [abs_of_nonpos (sub_nonpos.mpr ht.1), mul_neg_one]
  refine (norm_integral_le_abs_of_norm_le (g := fun t => (y-t)*s*M) ?_
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
    have ht' := uIoc_subset_uIcc ht
    rw [norm_smul, Real.norm_eq_abs, ← hb t ht']
    exact mul_le_mul_of_nonneg_left (hF t ht') (abs_nonneg _)
  rw [integral_mul_const, integral_mul_const, integral_sub intervalIntegrable_const
    ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _), integral_const, integral_id, smul_eq_mul,
    abs_mul, abs_mul, hs, abs_of_nonneg hM, mul_one,
    show (y-x)*y - (y^2-x^2)/2 = (y-x)^2/2 by ring, abs_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

theorem bernsteinSmooth (n : ℕ) (hn : 1 ≤ n) (f : ℝ → E)
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖bernstein n f x - f x‖ ≤
      sSup ((fun t => ‖iteratedDerivWithin 2 f (Icc 0 1) t‖) '' Icc 0 1) * x * (1-x) / (2*n) := by
  let S := Set.Icc (0:ℝ) 1
  let D := iteratedDerivWithin 1 f S
  let F := iteratedDerivWithin 2 f S
  let M := sSup ((fun t => ‖F t‖) '' S)
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_Icc zero_lt_one
  have hD : DifferentiableOn ℝ D S :=
    hf.differentiableOn_iteratedDerivWithin (by norm_num) hu
  have hF : ContinuousOn F S := hf.continuousOn_iteratedDerivWithin (by norm_num) hu
  have hM (t : ℝ) (ht : t ∈ S) : ‖F t‖ ≤ M :=
    le_csSup (isCompact_Icc.image_of_continuousOn hF.norm).bddAbove ⟨t,ht,rfl⟩
  refine (errorBound n hn f x hx (D x) (fun t => M/2 * (t-x)^2) ?_).trans ?_
  · intro y hy
    have sub : uIcc x y ⊆ S := uIcc_subset_Icc hx hy
    have hi : (∫ t in x..y, D t) = f y - f x := by
      apply integral_eq_sub_of_hasDeriv_right (hf.continuousOn.mono sub) _
        ((hD.continuousOn.mono sub).intervalIntegrable)
      intro t ht
      have hd := (hf.differentiableOn (by norm_num) t (sub (mem_Icc_of_Ioo ht))).hasDerivWithinAt
      unfold D
      rw [iteratedDerivWithin_one]
      exact ((hd.mono sub).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
    have he := integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
      (a := x) (b := y) (u := fun t => y-t) (u' := fun _ => (-1:ℝ)) (v := D) (v' := F)
      (fun t _ => by
        apply HasDerivAt.hasDerivWithinAt
        simpa using (hasDerivAt_id' t).const_sub y)
      (fun t ht => by
        unfold F
        rw [iteratedDerivWithin_succ]
        exact (hD t (sub ht)).hasDerivWithinAt.mono sub)
      intervalIntegrable_const ((hF.mono sub).intervalIntegrable)
    simp only [sub_self, zero_smul, zero_sub, neg_smul, one_smul, integral_neg, hi] at he
    rw [show f y - f x - (y-x) • D x = ∫ t in x..y, (y-t) • F t by rw [he]; abel]
    exact integralBound x y M ((norm_nonneg _).trans (hM x hx)) F
      (fun t ht => hM t (sub ht))
  · have e : (∑ j ∈ range (n+1), w n x j * (M/2 * ((j:ℝ)/n-x)^2)) =
        M/2 * bernstein n (fun t => (t-x)^2) x := by
      unfold bernstein blend
      rw [Finset.mul_sum]
      exact sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_left_comm]
    rw [e, bernsteinVariance n hn]
    change M/2 * (x*(1-x)/n) ≤ M*x*(1-x)/(2*n)
    exact le_of_eq (by ring)

theorem bernsteinShape : Expected.increasing ∧ Expected.decreasing ∧ Expected.convex :=
  ⟨bernstein_increasing, bernstein_decreasing, bernstein_convex⟩

end JointExpansions.AN13
