import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_TYPE_DEF
import Mathlib.Analysis.InnerProductSpace.Basic

namespace JointAnalysis.AN08
open SignLaw
open scoped InnerProductSpace BigOperators
universe u

theorem SignLaw.expectation_sign_mul {N : ℕ} (i j : Fin N) :
    (expectation fun ω => sign i ω * sign j ω) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simpa using expectation_sign i (fun t => t * t)
  rw [ite_eq_right hij]
  have h := independent (fun k t => (if k = i then t else 1) * (if k = j then t else 1))
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hij]

namespace Rademacher
variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {N : ℕ}

theorem expectation_norm_signSum_sq (x : Fin N → X) :
    (expectation fun ω => ‖signSum x ω‖ ^ 2) = ∑ i, ‖x i‖ ^ 2 := by
  unfold expectation signSum
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [← Finset.expect_mul]
  have h (j : Fin N) : (𝔼 ω, sign i ω * sign j ω) = if i = j then 1 else 0 :=
    expectation_sign_mul i j
  simp [h, ite_mul]

theorem quadraticMean_eq_listNorm_two (x : Fin N → X) :
    quadraticMean x = listNorm 2 x := by
  simp only [quadraticMean, moment, listNorm, Real.rpow_two, expectation_norm_signSum_sq]

theorem hilbert_type_cotype (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    hasType E 2 1 ∧ hasCotype E 2 1 := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    intro n x
    simp [quadraticMean_eq_listNorm_two]
  · refine ⟨le_rfl, ?_⟩
    intro n x
    simp [cotypeNorm, quadraticMean_eq_listNorm_two]

end Rademacher
end JointAnalysis.AN08
