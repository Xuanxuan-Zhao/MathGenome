import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.OneToTwo
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_KHINTCHINE

noncomputable section
open Filter
open scoped Topology
namespace JointAnalysis.AN08.Summing
open SignLaw
variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}

private theorem scalarEstimate {A : ℝ} (hA : 0 < A)
    (h : ∀ (n : ℕ) (a : Fin n → ℝ),
      A * Real.sqrt (∑ i, a i ^ 2) ≤ moment 1 (signSum a))
    (x : Fin N → 𝕜) :
    Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ (Real.sqrt 2 / A) *
      expectation (fun ω => ‖signSum x ω‖) := by
  let M := expectation (fun ω => ‖signSum x ω‖)
  have hM : 0 ≤ M := Finset.expect_nonneg fun _ _ => norm_nonneg _
  have part (L : 𝕜 →L[ℝ] ℝ) (hl : ∀ z, ‖L z‖ ≤ ‖z‖) :
      (∑ i, (L (x i)) ^ 2) ≤ (M / A) ^ 2 := by
    have he : moment 1 (signSum (fun i => L (x i))) ≤ M := by
      simp only [moment, div_one, Real.rpow_one]
      apply Finset.expect_le_expect
      intro ω _
      simpa only [signSum, map_sum, map_smul] using hl (signSum x ω)
    have hb : Real.sqrt (∑ i, (L (x i)) ^ 2) ≤ M / A := by
      rw [le_div_iff₀ hA, mul_comm]
      exact (h N _).trans he
    exact (Real.sqrt_le_iff.mp hb).2
  have hr : (∑ i, (RCLike.re (x i)) ^ 2) ≤ (M / A) ^ 2 :=
    part RCLike.reCLM RCLike.norm_re_le_norm
  have hi : (∑ i, (RCLike.im (x i)) ^ 2) ≤ (M / A) ^ 2 :=
    part RCLike.imCLM RCLike.norm_im_le_norm
  change _ ≤ Real.sqrt 2 / A * M
  rw [show Real.sqrt 2 / A * M = Real.sqrt 2 * (M / A) by ring]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), two_mul]
  simp only [RCLike.norm_sq_eq_def, Finset.sum_add_distrib, ← sq]
  exact add_le_add hr hi

private abbrev Seq (𝕜 : Type) [RCLike 𝕜] (p : ENNReal) := lp (fun _ : ℕ => 𝕜) p

private theorem partialBound (x : Seq 𝕜 1) (s : Finset ℕ) :
    ∑ j ∈ s, ‖x j‖ ≤ ‖x‖ := by
  simpa using lp.sum_rpow_le_norm_rpow (by simp) x s

private theorem signTest (ω : Fin N → Bool) :
    ∃ φ : Seq 𝕜 1 →L[𝕜] 𝕜, ‖φ‖ ≤ 1 ∧
      ∀ x, φ x = signSum (fun j : Fin N => x j.val) ω := by
  let φ : Seq 𝕜 1 →L[𝕜] 𝕜 :=
    ∑ j : Fin N, sign j ω • lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) 1 j.val
  have he (x : Seq 𝕜 1) : φ x = signSum (fun j : Fin N => x j.val) ω := by
    simp only [φ, sum_apply, smul_apply]
    rfl
  refine ⟨φ, φ.opNorm_le_bound zero_le_one ?_, he⟩
  intro x
  rw [he, one_mul, signSum]
  apply (norm_sum_le _ _).trans
  have hs (j : Fin N) : ‖sign j ω‖ = 1 := by unfold sign; split <;> simp
  simp only [norm_smul, hs, one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => ‖x j‖)]
  exact partialBound x _

private theorem inclusionBound (x : Seq 𝕜 1) :
    ‖lp.linearMapOfLE 𝕜 (fun _ : ℕ => 𝕜) (show (1 : ENNReal) ≤ 2 by norm_num) x‖ ≤
      1 * ‖x‖ := by
  rw [one_mul]
  apply lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _)
  intro s
  simp only [lp.coe_linearMapOfLE_apply, ENNReal.toReal_ofNat, Real.rpow_two, sq]
  apply le_trans _ (mul_le_mul_of_nonneg_right (partialBound x s) (norm_nonneg x))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm one_ne_zero x i) (norm_nonneg _)

private theorem partialLimit (x : Seq 𝕜 2) :
    Tendsto (fun n => Real.sqrt (∑ j : Fin n, ‖x j.val‖ ^ 2)) atTop (𝓝 ‖x‖) := by
  have h := (lp.hasSum_norm (by norm_num) x).tendsto_sum_nat.sqrt
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_sq (norm_nonneg _)] at h
  simpa only [Fin.sum_univ_eq_sum_range (fun j => ‖x j‖ ^ 2)] using h

private theorem meanBound {m : ℕ} (x : Fin m → Seq 𝕜 1) (n : ℕ) :
    (∑ i, expectation (fun ω => ‖signSum (fun j : Fin n => x i j.val) ω‖)) ≤
      weakNorm 𝕜 1 x := by
  unfold expectation
  rw [← Finset.expect_sum_comm]
  apply le_trans _ (Finset.expect_const
    (Finset.univ_nonempty (α := Fin n → Bool)) (weakNorm 𝕜 1 x)).le
  apply Finset.expect_le_expect
  intro ω _
  obtain ⟨φ, hφ, he⟩ := signTest (𝕜 := 𝕜) ω
  have h : listNorm 1 (φ ∘ x) ≤ weakNorm 𝕜 1 x :=
    (weakNorm_bounds 𝕜 le_rfl x).2.2.1.1 ⟨φ, hφ, rfl⟩
  simpa only [listNorm, div_one, Real.rpow_one, Function.comp_apply, he] using h

/-- The natural coordinate inclusion is absolutely 1-summing over either field. -/
theorem oneToTwo (𝕜 : Type) [RCLike 𝕜] :
    ∃ T : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] lp (fun _ : ℕ => 𝕜) 2,
      (∀ x j, T x j = x j) ∧ AbsolutelySumming 1 T := by
  let T : Seq 𝕜 1 →L[𝕜] Seq 𝕜 2 :=
    (lp.linearMapOfLE 𝕜 (fun _ : ℕ => 𝕜) (by norm_num : (1 : ENNReal) ≤ 2)).mkContinuous
      1 inclusionBound
  obtain ⟨A, B, hA, _, h⟩ := D01_KHINTCHINE.khintchine 1 zero_lt_one
  refine ⟨T, fun _ _ => rfl, Real.sqrt 2 / A, by positivity, ?_⟩
  intro m x
  simp only [listNorm, div_one, Real.rpow_one, Function.comp_apply]
  have ht := tendsto_finsetSum Finset.univ (fun i _ => partialLimit (T (x i)))
  apply le_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (meanBound x n)
    (show 0 ≤ Real.sqrt 2 / A by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    scalarEstimate hA (fun k a => (h k a).1) (fun j : Fin n => x i j.val)

end JointAnalysis.AN08.Summing
