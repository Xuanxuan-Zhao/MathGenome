import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities

open Matrix
open scoped MatrixOrder
namespace A056

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

private theorem detRoot_le_trace (hd : 1 ≤ d) {M : Mat} (h : M.PosSemidef) :
    M.det ^ (1 / (d : ℝ)) ≤ M.trace / d := by
  rw [h.1.det_eq_prod_eigenvalues, h.1.trace_eq_sum_eigenvalues]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  simpa [one_div] using Real.geom_mean_le_arith_mean Finset.univ
    (fun _ : Fin d => (1 : ℝ)) h.1.eigenvalues (by simp) (by simpa using hd')
    (fun i _ => h.eigenvalues_nonneg i)

private theorem detRoot_le_pairing (hd : 1 ≤ d) {M B : Mat} (hM : M.PosDef)
    (hB : B.PosDef) (hb : B.det = 1) :
    M.det ^ (1 / (d : ℝ)) ≤ (B * M).trace / d := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.posSemidef.nonneg
  change B = Cᴴ * C at hC
  have he : (C * M * Cᴴ).det = M.det := by
    rw [hC, det_mul] at hb
    rw [det_mul, det_mul, mul_comm _ (Cᴴ.det), ← mul_assoc, hb, one_mul]
  have ht := detRoot_le_trace hd (hM.posSemidef.mul_mul_conjTranspose_same C)
  rwa [he, trace_mul_cycle, ← hC] at ht

private theorem exists_detRoot_pairing (hd : 1 ≤ d) {M : Mat} (h : M.PosDef) :
    ∃ B : Mat, B.PosDef ∧ B.det = 1 ∧
      M.det ^ (1 / (d : ℝ)) = (B * M).trace / d := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  refine ⟨M.det ^ (1 / (d : ℝ)) • M⁻¹, h.inv.smul (Real.rpow_pos_of_pos h.det_pos _), ?_, ?_⟩
  · rw [det_smul, Fintype.card_fin, one_div, Real.rpow_inv_natCast_pow h.det_pos.le hd0,
      det_nonsing_inv, Ring.inverse_eq_inv, mul_inv_cancel₀ h.det_pos.ne']
  · rw [smul_mul_assoc, nonsing_inv_mul M (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
      trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_div_cancel_right₀ _ (by exact_mod_cast hd0)]

theorem concaveOn_detRoot (hd : 1 ≤ d) :
    ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.PosDef}
      (fun M => M.det ^ (1 / (d : ℝ))) := by
  have hc : Convex ℝ {M : Mat | M.PosDef} := by
    intro X hX Y hY a b ha hb hab
    change X.PosDef at hX
    change Y.PosDef at hY
    rcases ha.eq_or_lt with h | h
    · subst a
      simp only [zero_add] at hab
      simpa [hab] using hY
    · exact (hX.smul h).add_posSemidef (hY.posSemidef.smul hb)
  refine ⟨hc, ?_⟩
  intro X hX Y hY a b ha hb hab
  obtain ⟨B, hB, hb1, he⟩ := exists_detRoot_pairing hd (hc hX hY ha hb hab)
  dsimp only
  rw [he, mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
    add_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_div_assoc, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (detRoot_le_pairing hd hX hB hb1) ha)
    (mul_le_mul_of_nonneg_left (detRoot_le_pairing hd hY hB hb1) hb)

end A056
