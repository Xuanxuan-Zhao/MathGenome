import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.DivisorMoments
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.GaussianMarginal
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence

open Filter Finset Matrix MeasureTheory
open scoped RealInnerProductSpace Topology

namespace ShiftLimits

noncomputable section

private lemma iteratedDeriv_exp_mul (z : ℂ) (k : ℕ) :
    iteratedDeriv k (fun s : ℝ => Complex.exp ((s : ℂ) * z)) =
      fun s : ℝ => z ^ k * Complex.exp ((s : ℂ) * z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have h := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z).cexp.const_mul (z ^ k)
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h.deriv

/-- The integral Taylor remainder on the segment from zero to (z).
For a nonpositive real part, all exponentials along the segment have norm at most one. -/
private lemma exp_remainder_le (z : ℂ) (hz : z.re ≤ 0) (k : ℕ) :
    ‖Complex.exp z - ∑ l ∈ range (k + 1), z ^ l / (l.factorial : ℂ)‖ ≤
      ‖z‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  let f : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * z)
  have hf : ContDiff ℝ ⊤ f := by
    change ContDiff ℝ ⊤ (fun s => Complex.exp (Complex.ofRealCLM s * z))
    fun_prop
  have hD (l : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      iteratedDerivWithin l f (Set.Icc 0 1) s = z ^ l * f s := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hf.of_le le_top).contDiffAt hs]
    exact congrFun (iteratedDeriv_exp_mul z l) s
  have hP : taylorWithinEval f k (Set.Icc 0 1) 0 1 =
      ∑ l ∈ range (k + 1), z ^ l / (l.factorial : ℂ) := by
    rw [taylor_within_apply]
    apply sum_congr rfl
    intro l _
    rw [hD l 0 (by simp)]
    simp [f, Complex.real_smul, div_eq_mul_inv, mul_comm]
  have hR := taylor_integral_remainder (n := k) (x₀ := (0 : ℝ)) (x := 1)
    (hf.of_le le_top).contDiffOn
  rw [Set.uIcc_of_le zero_le_one, hP] at hR
  have hR' : Complex.exp z - ∑ l ∈ range (k + 1), z ^ l / (l.factorial : ℂ) =
      ∫ s in (0 : ℝ)..1, ((1 - s) ^ k / (k.factorial : ℝ)) • (z ^ (k + 1) * f s) := by
    rw [← show f 1 = Complex.exp z by simp [f], hR]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro s hs
    dsimp only
    rw [hD _ _ hs]
  rw [hR']
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  calc
    _ ≤ ∫ s in (0 : ℝ)..1, (‖z‖ ^ (k + 1) / (k.factorial : ℝ)) * (1 - s) ^ k := by
      apply intervalIntegral.integral_mono_on zero_le_one
      · exact (show Continuous (fun s : ℝ =>
          ‖((1 - s) ^ k / (k.factorial : ℝ)) • (z ^ (k + 1) * f s)‖) by
            dsimp [f]; fun_prop).intervalIntegrable ..
      · exact (show Continuous (fun s : ℝ =>
          (‖z‖ ^ (k + 1) / (k.factorial : ℝ)) * (1 - s) ^ k) by fun_prop).intervalIntegrable ..
      · intro s hs
        have hfs : ‖f s‖ ≤ 1 := by
          rw [show ‖f s‖ = Real.exp (s * z.re) by simp [f, Complex.norm_exp, Complex.mul_re]]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.1 hz)
        have : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
        rw [norm_smul, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc
          _ ≤ ((1 - s) ^ k / (k.factorial : ℝ)) * (‖z‖ ^ (k + 1) * 1) := by gcongr
          _ = _ := by ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ k), integral_pow]
      simp only [sub_self, sub_zero, one_pow, zero_pow (Nat.succ_ne_zero _), Nat.cast_add,
        Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev, one_mul]
      ring

private lemma integrable_uniformPrefix {E : Type*} [NormedAddCommGroup E]
    (N : ℕ+) (f : ℕ → E) : Integrable f (ProcessSpec.uniformPrefix N : Measure ℕ) := by
  change Integrable f (ProbabilityTheory.uniformOn (Set.Icc 1 (N : ℕ)))
  unfold ProbabilityTheory.uniformOn ProbabilityTheory.cond
  apply Integrable.smul_measure
  · change IntegrableOn f (Set.Icc 1 (N : ℕ)) Measure.count
    let s := Finset.Icc 1 (N : ℕ)
    rw [← Finset.coe_Icc, ← (s : Set ℕ).biUnion_of_singleton,
      integrableOn_finite_biUnion s.finite_toSet]
    intro n _
    exact integrableOn_singleton (by finiteness) (by simp)
  · simpa using (Set.nonempty_Icc.mpr N.property).ne_empty

private lemma characteristic_of_moments {N : ℕ → ℕ+} (X : ℕ → ℕ → ℝ)
    (σ t : ℝ) (hσ : 0 ≤ σ)
    (hOdd : ∀ k : ℕ, Tendsto (fun j =>
      ∫ n, X j n ^ (2 * k + 1) ∂(ProcessSpec.uniformPrefix (N j) : Measure ℕ)) atTop (𝓝 0))
    (hEven : ∀ k : ℕ, Tendsto (fun j =>
      ∫ n, X j n ^ (2 * k) ∂(ProcessSpec.uniformPrefix (N j) : Measure ℕ)) atTop
        (𝓝 (((2 * k).factorial : ℝ) * σ ^ k / (2 ^ k * (k.factorial : ℝ))))) :
    Tendsto (fun j => ∫ n, Complex.exp ((↑(t * X j n) : ℂ) * Complex.I)
      ∂(ProcessSpec.uniformPrefix (N j) : Measure ℕ)) atTop
      (𝓝 (Complex.exp (-(↑(t ^ 2 * σ) : ℂ) / 2))) := by
  let μ := fun j => (ProcessSpec.uniformPrefix (N j) : Measure ℕ)
  let A : ℂ := (t : ℂ) * Complex.I
  let q : ℝ := t ^ 2 * σ / 2
  have hq : 0 ≤ q := by positivity
  let C : ℕ → ℂ := fun k => A ^ k / (k.factorial : ℂ)
  let M : ℕ → ℕ → ℝ := fun k j => ∫ n, X j n ^ k ∂(μ j)
  -- Only the even terms of the empirical polynomial survive in the limit.
  let P : ℕ → ℕ → ℂ := fun r j => ∑ k ∈ range (2 * r), C k * (M k j : ℂ)
  let Q : ℕ → ℂ := fun r => ∑ k ∈ range r, ((-q : ℝ) : ℂ) ^ k / (k.factorial : ℂ)
  let B : ℕ → ℝ := fun r => q ^ r / (r.factorial : ℝ)
  let F : ℕ → ℂ := fun j => ∫ n, Complex.exp ((↑(t * X j n) : ℂ) * Complex.I) ∂(μ j)
  have hA : A ^ 2 = -(t : ℂ) ^ 2 := by simp [A, mul_pow, Complex.I_sq]
  have hEvenTerm (k : ℕ) :
      Tendsto (fun j => C (2 * k) * (M (2 * k) j : ℂ)) atTop
        (𝓝 (((-q : ℝ) : ℂ) ^ k / (k.factorial : ℂ))) := by
    let m : ℝ := ((2 * k).factorial : ℝ) * σ ^ k / (2 ^ k * (k.factorial : ℝ))
    have hc : Tendsto (fun j => (M (2 * k) j : ℂ)) atTop (𝓝 (m : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hEven k)
    have hlim : C (2 * k) * (m : ℂ) = ((-q : ℝ) : ℂ) ^ k / (k.factorial : ℂ) := by
      simp only [C, m, q, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
      rw [pow_mul, hA, ← neg_div, ← neg_mul, div_pow, mul_pow]
      ring_nf
      have hfac (l : ℕ) : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
      have htwo : (2 : ℂ) ≠ 0 := by norm_num
      field_simp [hfac, htwo]
    rw [← hlim]
    exact tendsto_const_nhds.mul hc
  have hOddTerm (k : ℕ) :
      Tendsto (fun j => C (2 * k + 1) * (M (2 * k + 1) j : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, mul_zero, M, μ, Function.comp_def] using
      (tendsto_const_nhds (x := C (2 * k + 1))).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (hOdd k))
  have hP (r : ℕ) : Tendsto (P r) atTop (𝓝 (Q r)) := by
    induction r with
    | zero => simp [P, Q]
    | succ r ih =>
      simpa only [P, Q, show 2 * (r + 1) = 2 * r + 1 + 1 by omega,
        sum_range_succ, add_zero] using (ih.add (hEvenTerm r)).add (hOddTerm r)
  have hPI (r j : ℕ) : P r j = ∫ n, (∑ k ∈ range (2 * r),
      ((↑(t * X j n) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) ∂(μ j) := by
    rw [integral_finsetSum _ (fun k _ => integrable_uniformPrefix (N j) _)]
    apply sum_congr rfl
    intro k _
    have heq (n : ℕ) : ((↑(t * X j n) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) =
        C k * (↑(X j n ^ k) : ℂ) := by
      push_cast
      rw [show (t : ℂ) * (X j n : ℂ) * Complex.I = A * (X j n : ℂ) by dsimp [A]; ring,
        mul_pow, mul_div_right_comm]
    simp_rw [heq, integral_const_mul, integral_complex_ofReal, M, μ]
  let R : ℕ → ℕ → ℝ := fun r j =>
    (t ^ (2 * r) / ((2 * r).factorial : ℝ)) * M (2 * r) j
  have hR (r : ℕ) : Tendsto (R r) atTop (𝓝 (B r)) := by
    have h := (tendsto_const_nhds (x := t ^ (2 * r) / ((2 * r).factorial : ℝ))).mul (hEven r)
    convert h using 2
    dsimp [B, q]
    rw [div_pow, mul_pow, pow_mul]
    have hf (l : ℕ) : (l.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
    have htwo : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hf, htwo]
  have hRem (r : ℕ) (hr : 0 < r) (j : ℕ) : ‖F j - P r j‖ ≤ R r j := by
    rw [hPI]
    dsimp only [F]
    rw [← integral_sub (integrable_uniformPrefix (N j) _) (integrable_uniformPrefix (N j) _)]
    apply (norm_integral_le_integral_norm _).trans
    dsimp only [R, M]
    rw [← integral_const_mul]
    apply integral_mono (integrable_uniformPrefix (N j) _) (integrable_uniformPrefix (N j) _)
    intro n
    have h1 : 2 * r - 1 + 1 = 2 * r := by omega
    have h := exp_remainder_le ((↑(t * X j n) : ℂ) * Complex.I) (by simp) (2 * r - 1)
    rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      ← abs_pow, abs_of_nonneg (by rw [pow_mul]; positivity), mul_pow, mul_div_right_comm] at h
    exact h
  -- The surviving polynomial is also the degree r - 1 Taylor polynomial
  -- for the limiting exponential at -q. Its remainder has the same limiting bound.
  have hRemQ (r : ℕ) (hr : 0 < r) : ‖Q r - Complex.exp ((-q : ℝ) : ℂ)‖ ≤ B r := by
    have h1 : r - 1 + 1 = r := by omega
    have h := exp_remainder_le ((-q : ℝ) : ℂ) (by simpa using neg_nonpos.mpr hq) (r - 1)
    simpa [Q, B, h1, norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg hq] using h
  have hB : Tendsto B atTop (𝓝 0) := by
    exact (FloorSemiring.tendsto_pow_div_factorial_atTop q).congr (fun _ => rfl)
  change Tendsto F atTop (𝓝 (Complex.exp (-(↑(t ^ 2 * σ) : ℂ) / 2)))
  rw [← show ((-q : ℝ) : ℂ) = -(↑(t ^ 2 * σ) : ℂ) / 2 by push_cast [q]; ring]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hsmall⟩ : ∃ r : ℕ, 0 < r ∧ B r < ε / 2 := by
    exact ((eventually_gt_atTop 0).and (hB.eventually_lt_const (by linarith))).exists
  have hbound : Tendsto (fun j => R r j + ‖P r j - Q r‖ + B r) atTop (𝓝 (B r + B r)) := by
    simpa using ((hR r).add (((hP r).sub_const (Q r)).norm)).add_const (B r)
  filter_upwards [hbound.eventually_lt_const (show B r + B r < ε by linarith)] with j hj
  rw [dist_eq_norm]
  calc
    _ ≤ ‖F j - P r j‖ + ‖P r j - Q r‖ + ‖Q r - Complex.exp ((-q : ℝ) : ℂ)‖ := by
      have h₁ := dist_triangle (F j) (P r j) (Complex.exp ((-q : ℝ) : ℂ))
      have h₂ := dist_triangle (P r j) (Q r) (Complex.exp ((-q : ℝ) : ℂ))
      simp only [dist_eq_norm] at h₁ h₂
      linarith
    _ ≤ R r j + ‖P r j - Q r‖ + B r := by gcongr; exacts [hRem r hr j, hRemQ r hr]
    _ < ε := hj

theorem markMarginal_characteristic : GaussianMarginalSpec.characteristicStatement := by
  intro N d data v t
  have hm := divisorMoments_tendsto data v
  have hσ : 0 ≤ v ⬝ᵥ data.covariance *ᵥ v := by
    simpa using (MarkData.covariance_posSemidef data).dotProduct_mulVec_nonneg (fun k => v k)
  apply characteristic_of_moments _ _ _ hσ
  · simpa only [prefixAverage_eq_integral_uniformPrefix] using hm.1
  · simpa only [prefixAverage_eq_integral_uniformPrefix] using hm.2

theorem markMarginal_tendsto : GaussianMarginalSpec.convergenceStatement := by
  intro N d data
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro v
  rw [MarkData.charFun_markGaussian data]
  have h := markMarginal_characteristic data v 1
  simp only [one_mul, one_pow] at h
  convert h using 2
  unfold GaussianMarginalSpec.marginalLaw
  rw [ProbabilityMeasure.toMeasure_map, charFun_apply,
    integral_map (measurable_of_countable _).aemeasurable
      (by fun_prop : AEStronglyMeasurable _ _)]
  simp only [real_inner_comm _ v]

end

end ShiftLimits
