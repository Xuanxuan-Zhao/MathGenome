import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C02_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C02_09

open SingleVariableAnalysis

namespace FourVolumes.AN01

theorem realGeometricSquareCoeff (r : ℝ) (n : ℕ) :
    realCauchyProduct (fun j => r ^ j) (fun k => r ^ k) n =
      ((n : ℝ) + 1) * r ^ n := by
  unfold realCauchyProduct
  calc
    _ = ∑ _k ∈ Finset.range (n + 1), r ^ n := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem realGeometricSquare (r : ℝ) (hr : |r| < 1) :
    RealSeriesHasSum (fun n => ((n : ℝ) + 1) * r ^ n) ((1 - r) ^ 2)⁻¹ ∧
    RealSeriesAbsolutelyConverges (fun n => ((n : ℝ) + 1) * r ^ n) := by
  obtain ⟨hs, ha⟩ := realGeometricSeries r hr
  rw [← funext (realGeometricSquareCoeff r), ← inv_pow, pow_two]
  exact ⟨realMertens _ _ _ _ ha hs hs, realCauchyProductAbsolute _ _ ha ha⟩

end FourVolumes.AN01
