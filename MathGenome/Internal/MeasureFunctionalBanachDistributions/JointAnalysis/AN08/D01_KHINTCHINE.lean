import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_KAHANE

namespace JointAnalysis.AN08.D01_KHINTCHINE
open SignLaw

theorem sign_orthogonal {N : ℕ} (i j : Fin N) (h : i ≠ j) :
    expectation (fun ω => sign i ω * sign j ω) = 0 := by
  have e := independent (fun k t =>
    (if k = i then t else 1) * (if k = j then t else 1))
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at e
  rw [e]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  norm_num [h]

theorem moment_two (N : ℕ) (a : Fin N → ℝ) :
    moment 2 (signSum a) = Real.sqrt (∑ i, a i ^ 2) := by
  simp only [moment, Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [expectation, signSum, smul_eq_mul, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.expect_sum_comm, Finset.sum_eq_single i]
  · have diag (ω : Fin N → Bool) :
        sign i ω * a i * (sign i ω * a i) = a i * a i := by
      unfold sign
      split <;> simp
    simp [diag]
  · intro j _ hj
    simp_rw [mul_mul_mul_comm (sign j _) (a j) (sign i _) (a i), ← Finset.expect_mul]
    rw [← expectation, sign_orthogonal j i hj, zero_mul]
  · simp

theorem khintchine (p : ℝ) (hp : 0 < p) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (N : ℕ) (a : Fin N → ℝ),
        A * Real.sqrt (∑ i, a i ^ 2) ≤ moment p (signSum a) ∧
        moment p (signSum a) ≤ B * Real.sqrt (∑ i, a i ^ 2) := by
  obtain ⟨K, hK, lower⟩ := D01_KAHANE.kahane.{0} p 2 hp (by norm_num)
  obtain ⟨B, hB, upper⟩ := D01_KAHANE.kahane.{0} 2 p (by norm_num) hp
  refine ⟨K⁻¹, B, inv_pos.mpr hK, hB, ?_⟩
  intro N a
  rw [← moment_two N a]
  exact ⟨(inv_mul_le_iff₀ hK).mpr (lower ℝ N a), upper ℝ N a⟩

end JointAnalysis.AN08.D01_KHINTCHINE
