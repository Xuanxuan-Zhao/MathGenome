import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D03_06

open SingleVariableAnalysis Finset

namespace FourVolumes.AN01

private theorem slowOscillation_of_coeffBound {E : Type*} [NormedAddCommGroup E]
    (a : ℕ → E) (M : ℝ) (ha : ∀ j : ℕ, 1 ≤ j → ‖a j‖ ≤ M / (j : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 1 < L ∧ ∃ N : ℕ,
      ∀ n k : ℕ, N ≤ n → n ≤ k → (k : ℝ) ≤ L * n →
        ‖(∑ j ∈ range (k+1), a j) - ∑ j ∈ range (n+1), a j‖ ≤ ε := by
  intro ε hε
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (ha 1 le_rfl)
  let δ := ε / (M + 1)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨1 + δ, lt_add_of_pos_right _ hd, 1, ?_⟩
  intro n k hn hnk hk
  rw [← sum_Ico_eq_sub a (Nat.succ_le_succ hnk)]
  have hc : ((Ico (n+1) (k+1)).card : ℝ) = (k : ℝ) - n := by
    simp [Nat.card_Ico, Nat.cast_sub hnk]
  calc
    _ ≤ ∑ j ∈ Ico (n+1) (k+1), ‖a j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Ico (n+1) (k+1), M / ((n : ℝ) + 1) := by
      apply sum_le_sum
      intro j hj
      have hjn := (mem_Ico.mp hj).1
      exact (ha j (by omega)).trans
        (div_le_div_of_nonneg_left hM (by positivity) (by exact_mod_cast hjn))
    _ = M * (((k : ℝ) - n) / (n + 1 : ℝ)) := by
      rw [sum_const, nsmul_eq_mul, hc, ← mul_div_assoc, mul_comm _ M, mul_div_assoc]
    _ ≤ M * δ := by
      apply mul_le_mul_of_nonneg_left _ hM
      rw [div_le_iff₀ (by positivity)]
      linarith
    _ ≤ (M + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hd.le
    _ = ε := mul_div_cancel₀ _ (by positivity : M + 1 ≠ 0)

theorem realSeriesHasSum_of_cesaro_coeffBound (a : ℕ → ℝ) (S M : ℝ)
    (h : RealSeriesCesaroHasSum a S) (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ M / (n : ℝ)) :
    RealSeriesHasSum a S :=
  realSeriesHasSum_of_cesaro_slowOscillation a S h (slowOscillation_of_coeffBound a M ha)

theorem complexSeriesHasSum_of_cesaro_coeffBound (a : ℕ → ℂ) (S : ℂ) (M : ℝ)
    (h : ComplexSeriesCesaroHasSum a S) (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ M / (n : ℝ)) :
    ComplexSeriesHasSum a S :=
  complexSeriesHasSum_of_cesaro_slowOscillation a S h (slowOscillation_of_coeffBound a M ha)

end FourVolumes.AN01
