import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.LittlewoodData

noncomputable section
namespace FourVolumes.AN01.Littlewood

abbrev b := Specs.FourVolumes.AN01.Littlewood.b
abbrev H := Specs.FourVolumes.AN01.Littlewood.H
abbrev t := Specs.FourVolumes.AN01.Littlewood.t
abbrev errorTerm := Specs.FourVolumes.AN01.Littlewood.errorTerm
abbrev weightedTerm := Specs.FourVolumes.AN01.Littlewood.weightedTerm
abbrev E := Specs.FourVolumes.AN01.Littlewood.E
abbrev Q := Specs.FourVolumes.AN01.Littlewood.Q

theorem H_b : H b = 1 := by
  apply if_pos
  exact ⟨le_rfl, Real.exp_le_one_iff.mpr (neg_nonpos.mpr zero_le_one)⟩

theorem H_t (n : ℕ) (N : {N : ℕ // 0 < N}) :
    H (t n N) = if n ≤ N.val then 1 else 0 := by
  have hN : 0 < (N.val : ℝ) := Nat.cast_pos.mpr N.property
  have upper : t n N ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg n)) hN.le)
  have lower : b ≤ t n N ↔ n ≤ N.val := by
    change Real.exp (-1) ≤ Real.exp (-(n : ℝ) / (N.val : ℝ)) ↔ _
    rw [Real.exp_le_exp, le_div_iff₀ hN, neg_one_mul, neg_le_neg_iff, Nat.cast_le]
  simp only [H, Specs.FourVolumes.AN01.Littlewood.H, upper, and_true, lower]

theorem H_t_eq_one_iff (n : ℕ) (N : {N : ℕ // 0 < N}) :
    H (t n N) = 1 ↔ n ≤ N.val := by
  simp [H_t]

end FourVolumes.AN01.Littlewood
