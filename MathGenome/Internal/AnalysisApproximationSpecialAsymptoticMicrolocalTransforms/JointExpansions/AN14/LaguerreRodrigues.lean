import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LaguerreRodrigues
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set Polynomial Filter
open scoped Topology
noncomputable section
namespace JointExpansions.AN14

private lemma rawDegree (a : ℝ) (n : ℕ) :
    (laguerreRaw n a).degree = n ∧ (laguerreRaw n a).leadingCoeff = (-1 : ℝ)^n := by
  induction n generalizing a with
  | zero => simp [laguerreRaw]
  | succ n ih =>
    obtain ⟨hd, hl⟩ := ih (a+1)
    let p := laguerreRaw n (a+1)
    have hp : p ≠ 0 := by
      intro h
      change p.degree = _ at hd
      simp [h] at hd
    have h : (C (a+1)*p + X*derivative p).degree < (X*p).degree := by
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · rw [← smul_eq_C_mul, mul_comm X]
        exact (degree_smul_le _ _).trans_lt (degree_lt_degree_mul_X hp)
      · rw [mul_comm X, mul_comm X, degree_mul_X, degree_mul_X]
        exact WithBot.add_lt_add_right (by simp) (degree_derivative_lt hp)
    rw [laguerreRaw]
    rw [degree_sub_eq_right_of_degree_lt h, leadingCoeff_sub_of_degree_lt' h,
      leadingCoeff_mul, leadingCoeff_X, hl, mul_comm X, degree_mul_X, hd]
    simp [pow_succ]

theorem laguerre_degree (a : ℝ) (n : ℕ) : (laguerre a n).degree = n ∧
    (laguerre a n).leadingCoeff = (-1 : ℝ)^n / n.factorial := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [laguerre, degree_C_mul (inv_ne_zero hn), leadingCoeff_mul, leadingCoeff_C,
    (rawDegree a n).1, (rawDegree a n).2, div_eq_mul_inv, mul_comm]
  exact ⟨rfl,rfl⟩

private def W (a : ℝ) (x : ℝ) := x ^ a * Real.exp (-x)
private def V (n : ℕ) (a x : ℝ) := (laguerreRaw n a).eval x * W a x

private lemma step (n : ℕ) (a x : ℝ) (hx : 0 < x) :
    HasDerivAt (V n (a+1)) (V (n+1) a x) x := by
  have h := ((laguerreRaw n (a+1)).hasDerivAt x).mul
    ((Real.hasDerivAt_rpow_const (p := a+1) (Or.inl hx.ne')).mul
      (hasDerivAt_id' x).neg.exp)
  convert h using 1 <;> try rfl
  simp only [Pi.mul_apply, Pi.neg_apply, V, W, laguerreRaw, eval_sub, eval_mul, eval_add, eval_C, eval_X,
    add_sub_cancel_right, Real.rpow_add_one hx.ne']
  ring

private lemma rawRod (n : ℕ) (a x : ℝ) (hx : 0 < x) :
    iteratedDeriv n (fun t : ℝ => Real.exp (-t) * t ^ ((n : ℝ)+a)) x = V n a x := by
  induction n generalizing a x with
  | zero => simp [V, W, laguerreRaw, mul_comm]
  | succ n ih =>
    rw [iteratedDeriv_succ, Nat.cast_succ, show (n : ℝ)+1+a = n+(a+1) by ring]
    apply Eq.trans _ (step n a x hx).deriv
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [lt_mem_nhds hx] with y hy using ih (a+1) y hy

theorem laguerre_rodrigues (a : ℝ) (_ha : -1 < a) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    (laguerre a n).eval x = Real.exp x * x ^ (-a) / n.factorial *
      iteratedDeriv n (fun t : ℝ => Real.exp (-t) * t ^ ((n : ℝ) + a)) x := by
  rw [rawRod n a x hx, laguerre, eval_mul, eval_C, V, W, Real.rpow_neg hx.le, Real.exp_neg]
  have hx' := Real.rpow_pos_of_pos hx a
  field_simp

private lemma weighted (p : ℝ[X]) (a : ℝ) (ha : -1 < a) :
    IntegrableOn (fun x => p.eval x * W a x) (Ioi 0) ∧
    Tendsto (fun x => p.eval x * W a x) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, add_mul]
    exact ⟨hp.1.add hq.1, by simpa using hp.2.add hq.2⟩
  | monomial n c =>
    have he (x : ℝ) (hx : 0 < x) :
        (monomial n c).eval x * W a x = c * (Real.exp (-x) * x ^ ((n : ℝ)+a)) := by
      rw [W, eval_monomial, Real.rpow_add hx, Real.rpow_natCast]
      ring
    constructor
    · have h := Real.GammaIntegral_convergent (s := n+a+1) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
      simp only [add_sub_cancel_right] at h
      apply (h.const_mul c).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (he x hx).symm
    · have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ)+a) 1 one_pos).const_mul c
      rw [mul_zero] at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [he x hx, neg_one_mul, mul_comm (Real.exp _)]

private lemma weightedV (n : ℕ) (a : ℝ) (ha : -1 < a) (q : ℝ[X]) :
    IntegrableOn (fun x => q.eval x * V n a x) (Ioi 0) ∧
    Tendsto (fun x => q.eval x * V n a x) atTop (𝓝 0) := by
  simpa only [eval_mul, mul_assoc, V] using weighted (q * laguerreRaw n a) a ha

private lemma zeroV (n : ℕ) (a : ℝ) (ha : 0 < a) (q : ℝ[X]) :
    Tendsto (fun x => q.eval x * V n a x) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun x => q.eval x * V n a x) 0 := by
    unfold V W
    refine (q.hasDerivAt 0).continuousAt.mul (((laguerreRaw n a).hasDerivAt 0).continuousAt.mul ?_)
    fun_prop (disch := positivity)
  simpa [V, W, Real.zero_rpow ha.ne'] using h.continuousWithinAt (s := Ioi 0) |>.tendsto

theorem laguerre_endpoints (a : ℝ) (ha : -1 < a) (n k : ℕ) (hk : k < n) (q : ℝ[X]) :
    let f := fun x : ℝ => q.eval x *
      iteratedDeriv k (fun t : ℝ => Real.exp (-t) * t ^ ((n : ℝ) + a)) x
    Tendsto f (𝓝[>] 0) (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
  let b := (n : ℝ) + a - k
  have hb : 0 < b := by
    have h : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    unfold b
    linarith
  rw [show (n : ℝ) + a = k + b by unfold b; ring]
  constructor
  · apply (zeroV k b hb q).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [rawRod k b x hx]
  · apply (weightedV k b (by linarith) q).2.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [rawRod k b x hx]

private lemma rawPair (a : ℝ) (ha : -1 < a) (n : ℕ) (q : ℝ[X]) :
    (∫ x in Ioi (0 : ℝ), q.eval x * V n a x) =
    (-1 : ℝ)^n * ∫ x in Ioi (0 : ℝ), ((derivative^[n]) q).eval x * W (n+a) x := by
  induction n generalizing a q with
  | zero => simp [V, laguerreRaw]
  | succ n ih =>
    have hb : -1 < a+1 := by linarith
    have h := integral_Ioi_mul_deriv_eq_deriv_mul
      (u := fun x => q.eval x) (u' := fun x => (derivative q).eval x)
      (v := V n (a+1)) (v' := V (n+1) a)
      (fun x _ => q.hasDerivAt x) (fun x hx => step n a x hx)
      (weightedV (n+1) a ha q).1 (weightedV n (a+1) hb (derivative q)).1
      (zeroV n (a+1) (by linarith) q) (weightedV n (a+1) hb q).2
    rw [h, ih (a+1) hb (derivative q), Function.iterate_succ_apply, Nat.cast_succ,
      show (n : ℝ)+1+a = n+(a+1) by ring, pow_succ]
    ring

theorem laguerre_pairing (a : ℝ) (ha : -1 < a) (n : ℕ) (q : ℝ[X]) :
    IntegrableOn (fun x => (laguerre a n).eval x * q.eval x * (x ^ a * Real.exp (-x))) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), (laguerre a n).eval x * q.eval x * (x ^ a * Real.exp (-x))) =
      (-1 : ℝ)^n / n.factorial *
        ∫ x in Ioi (0 : ℝ), ((derivative^[n]) q).eval x * (x ^ ((n : ℝ)+a) * Real.exp (-x)) := by
  have he (x : ℝ) : (laguerre a n).eval x * q.eval x * (x ^ a * Real.exp (-x)) =
      (n.factorial : ℝ)⁻¹ * (q.eval x * V n a x) := by
    rw [laguerre, eval_mul, eval_C, V, W]
    ring
  simp_rw [he]
  refine ⟨(weightedV n a ha q).1.const_mul _, ?_⟩
  rw [integral_const_mul, rawPair a ha, div_eq_mul_inv]
  unfold W
  ring

theorem laguerre_orthogonal (a : ℝ) (ha : -1 < a) (n m : ℕ) (hne : n ≠ m) :
    (∫ x in Ioi (0 : ℝ), (laguerre a n).eval x * (laguerre a m).eval x *
      (x ^ a * Real.exp (-x))) = 0 := by
  wlog h : m < n generalizing n m
  · simp_rw [mul_comm ((laguerre a n).eval _) ((laguerre a m).eval _)]
    exact this m n hne.symm (by omega)
  have hd : (laguerre a m).degree < n := by
    rw [(laguerre_degree a m).1]
    exact_mod_cast h
  rw [(laguerre_pairing a ha n _).2, iterate_derivative_eq_zero_of_degree_lt hd]
  simp

theorem laguerre_norm (a : ℝ) (ha : -1 < a) (n : ℕ) :
    (∫ x in Ioi (0 : ℝ), (laguerre a n).eval x * (laguerre a n).eval x *
      (x ^ a * Real.exp (-x))) = Real.Gamma (n+a+1) / n.factorial := by
  obtain ⟨hd, hl⟩ := laguerre_degree a n
  have hn := natDegree_eq_of_degree_eq_some hd
  have hc : (derivative^[n]) (laguerre a n) = C ((-1 : ℝ)^n) := by
    have hz := natDegree_iterate_derivative (laguerre a n) n
    rw [hn, Nat.sub_self] at hz
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz), coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    rw [leadingCoeff, hn] at hl
    rw [hl]
    congr 1
    field_simp
  rw [(laguerre_pairing a ha n _).2, hc, Real.Gamma_eq_integral (by linarith [Nat.cast_nonneg (α := ℝ) n])]
  simp only [eval_C, add_sub_cancel_right, integral_const_mul]
  simp_rw [mul_comm (Real.exp _) (_ ^ ((n : ℝ)+a))]
  have hs : (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := by rw [← mul_pow]; simp
  field_simp
  linear_combination (∫ x in Ioi (0 : ℝ), x ^ ((n : ℝ)+a) * Real.exp (-x)) * hs

end JointExpansions.AN14
