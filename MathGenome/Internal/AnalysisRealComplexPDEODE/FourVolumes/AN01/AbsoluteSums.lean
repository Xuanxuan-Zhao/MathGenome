import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Series

open SingleVariableAnalysis

namespace FourVolumes.AN01

private theorem nonnegativeSeries_iff_summable (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) :
    RealSeriesConverges b ↔ Summable b := by
  constructor
  · rintro ⟨S, hS⟩
    exact (real_nonnegative_hasSum_of_series b hb S hS).summable
  · intro h
    exact ⟨_, real_series_hasSum_of_hasSum b _ h.hasSum⟩

theorem realAbsolute_iff_summable_norm (a : ℕ → ℝ) :
    RealSeriesAbsolutelyConverges a ↔ Summable (fun n => ‖a n‖) :=
  (realSeriesAbsolutelyConverges_iff a).trans
    (nonnegativeSeries_iff_summable _ (fun n => norm_nonneg (a n)))

theorem realSeriesHasSum_iff_hasSum_of_absolute (a : ℕ → ℝ) (S : ℝ)
    (ha : RealSeriesAbsolutelyConverges a) :
    RealSeriesHasSum a S ↔ HasSum a S := by
  have hn := (realAbsolute_iff_summable_norm a).mp ha
  rw [realSeriesHasSum_iff, hasSum_iff_tendsto_nat_of_summable_norm hn]
  exact (tendsto_sum_range_iff_inclusive a S).symm

theorem realSeriesHasSum_iff_tsum_eq_of_absolute (a : ℕ → ℝ) (S : ℝ)
    (ha : RealSeriesAbsolutelyConverges a) :
    RealSeriesHasSum a S ↔ (∑' n, a n) = S := by
  rw [realSeriesHasSum_iff_hasSum_of_absolute a S ha]
  have hs : Summable a := ((realAbsolute_iff_summable_norm a).mp ha).of_norm
  exact ⟨fun h => h.tsum_eq, fun h => h ▸ hs.hasSum⟩

theorem complexAbsolute_iff_summable_norm (a : ℕ → ℂ) :
    ComplexSeriesAbsolutelyConverges a ↔ Summable (fun n => ‖a n‖) :=
  (complexSeriesAbsolutelyConverges_iff a).trans
    (nonnegativeSeries_iff_summable _ (fun n => norm_nonneg (a n)))

theorem complexSeriesHasSum_iff_hasSum_of_absolute (a : ℕ → ℂ) (S : ℂ)
    (ha : ComplexSeriesAbsolutelyConverges a) :
    ComplexSeriesHasSum a S ↔ HasSum a S := by
  have hn := (complexAbsolute_iff_summable_norm a).mp ha
  rw [complexSeriesHasSum_iff, hasSum_iff_tendsto_nat_of_summable_norm hn]
  exact (tendsto_sum_range_iff_inclusive a S).symm

theorem complexSeriesHasSum_iff_tsum_eq_of_absolute (a : ℕ → ℂ) (S : ℂ)
    (ha : ComplexSeriesAbsolutelyConverges a) :
    ComplexSeriesHasSum a S ↔ (∑' n, a n) = S := by
  rw [complexSeriesHasSum_iff_hasSum_of_absolute a S ha]
  have hs : Summable a := ((complexAbsolute_iff_summable_norm a).mp ha).of_norm
  exact ⟨fun h => h.tsum_eq, fun h => h ▸ hs.hasSum⟩

end FourVolumes.AN01
