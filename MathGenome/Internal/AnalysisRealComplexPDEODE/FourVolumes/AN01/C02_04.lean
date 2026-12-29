import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Series

open SingleVariableAnalysis

namespace FourVolumes.AN01

theorem realGeometricSeries (q : ℝ) (hq : |q| < 1) :
    RealSeriesHasSum (fun n => q ^ n) (1 - q)⁻¹ ∧
    RealSeriesAbsolutelyConverges (fun n => q ^ n) := by
  constructor
  · simpa only [one_div] using real_geometric_series_hasSum q hq
  · simp only [RealSeriesAbsolutelyConverges, abs_pow]
    exact (real_geometric_series_converges_iff |q|).mpr (by rwa [abs_abs])

theorem realGeometricDivergence (q : ℝ) (hq : 1 ≤ |q|) :
    ¬ RealSeriesConverges (fun n => q ^ n) :=
  fun h => (not_lt_of_ge hq) ((real_geometric_series_converges_iff q).mp h)

theorem complexGeometricSeries (q : ℂ) (hq : ‖q‖ < 1) :
    ComplexSeriesHasSum (fun n => q ^ n) (1 - q)⁻¹ ∧
    ComplexSeriesAbsolutelyConverges (fun n => q ^ n) := by
  constructor
  · simpa only [one_div] using complex_geometric_series_hasSum q hq
  · rw [complexSeriesAbsolutelyConverges_iff]
    simp only [norm_pow]
    exact (real_geometric_series_converges_iff ‖q‖).mpr (by rwa [abs_of_nonneg (norm_nonneg q)])

theorem complexGeometricDivergence (q : ℂ) (hq : 1 ≤ ‖q‖) :
    ¬ ComplexSeriesConverges (fun n => q ^ n) :=
  fun h => (not_lt_of_ge hq) ((complex_geometric_series_converges_iff q).mp h)

end FourVolumes.AN01
