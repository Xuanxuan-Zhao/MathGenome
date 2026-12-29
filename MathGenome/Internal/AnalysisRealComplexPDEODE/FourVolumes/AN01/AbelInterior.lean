import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D03_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C02_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.AbsoluteSums

open SingleVariableAnalysis Filter
open scoped Topology

namespace FourVolumes.AN01

private theorem summableAtSmallerRadius (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    {r ρ : ℝ} (hr : 0 < r) (hlt : r < ρ)
    (h : Tendsto (fun n => b n * ρ ^ n) atTop (𝓝 0)) :
    Summable (fun n => b n * r ^ n) := by
  obtain ⟨C, hC⟩ := h.bddAbove_range
  have hρ := hr.trans hlt
  have hq := div_pos hr hρ
  have hg := summable_geometric_of_lt_one hq.le ((div_lt_one hρ).mpr hlt)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hb n) (pow_nonneg hr.le n))
    (fun n => ?_) (hg.mul_left C)
  calc
    b n * r ^ n = b n * ρ ^ n * (r / ρ) ^ n := by
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hρ.ne']
    _ ≤ C * (r / ρ) ^ n :=
      mul_le_mul_of_nonneg_right (hC (Set.mem_range_self n)) (pow_nonneg hq.le n)

theorem realAbelInterior (a : ℕ → ℝ) (A : ℝ → ℝ)
    (hA : ∀ r : ℝ, 0 < r → r < 1 → RealSeriesHasSum (fun n => a n * r ^ n) (A r))
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    RealSeriesAbsolutelyConverges (fun n => a n * r ^ n) ∧
      HasSum (fun n => a n * r ^ n) (A r) := by
  obtain ⟨ρ, hlt, hρ1⟩ := exists_between hr1
  have hρ := hr.trans hlt
  have ht := (realSequenceConverges_iff _ _).mp
    (realSeriesTermLimit _ ⟨_, hA ρ hρ hρ1⟩)
  have ha : RealSeriesAbsolutelyConverges (fun n => a n * r ^ n) := by
    apply (realAbsolute_iff_summable_norm _).mpr
    have hs := summableAtSmallerRadius (fun n => ‖a n‖) (fun n => norm_nonneg _)
      hr hlt (by simpa only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hρ, norm_zero, abs_zero] using ht.norm)
    simpa only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hr] using hs
  exact ⟨ha, (realSeriesHasSum_iff_hasSum_of_absolute _ _ ha).mp (hA r hr hr1)⟩

theorem realAbelHasSum_iff_tendsto_tsum (a : ℕ → ℝ) (A : ℝ → ℝ)
    (hA : ∀ r : ℝ, 0 < r → r < 1 → RealSeriesHasSum (fun n => a n * r ^ n) (A r))
    (S : ℝ) : RealAbelHasSum a S ↔
      Tendsto (fun r : ℝ => ∑' n, a n * r ^ n) (𝓝[<] (1 : ℝ)) (𝓝 S) := by
  constructor
  · rintro ⟨B, hB, hlim⟩
    apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact (realAbelInterior a B hB r hr.1 hr.2).2.tsum_eq.symm
  · intro hlim
    refine ⟨A, hA, hlim.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact (realAbelInterior a A hA r hr.1 hr.2).2.tsum_eq

theorem complexAbelInterior (a : ℕ → ℂ) (A : ℝ → ℂ)
    (hA : ∀ r : ℝ, 0 < r → r < 1 → ComplexSeriesHasSum (fun n => a n * (r : ℂ) ^ n) (A r))
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ComplexSeriesAbsolutelyConverges (fun n => a n * (r : ℂ) ^ n) ∧
      HasSum (fun n => a n * (r : ℂ) ^ n) (A r) := by
  obtain ⟨ρ, hlt, hρ1⟩ := exists_between hr1
  have hρ := hr.trans hlt
  have ht := (complexSequenceConverges_iff _ _).mp
    (complexSeriesTermLimit _ ⟨_, hA ρ hρ hρ1⟩)
  have ha : ComplexSeriesAbsolutelyConverges (fun n => a n * (r : ℂ) ^ n) := by
    apply (complexAbsolute_iff_summable_norm _).mpr
    have hs := summableAtSmallerRadius (fun n => ‖a n‖) (fun n => norm_nonneg _)
      hr hlt (by simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, norm_zero, abs_zero] using ht.norm)
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hs
  exact ⟨ha, (complexSeriesHasSum_iff_hasSum_of_absolute _ _ ha).mp (hA r hr hr1)⟩

theorem complexAbelHasSum_iff_tendsto_tsum (a : ℕ → ℂ) (A : ℝ → ℂ)
    (hA : ∀ r : ℝ, 0 < r → r < 1 → ComplexSeriesHasSum (fun n => a n * (r : ℂ) ^ n) (A r))
    (S : ℂ) : ComplexAbelHasSum a S ↔
      Tendsto (fun r : ℝ => ∑' n, a n * (r : ℂ) ^ n) (𝓝[<] (1 : ℝ)) (𝓝 S) := by
  constructor
  · rintro ⟨B, hB, hlim⟩
    apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact (complexAbelInterior a B hB r hr.1 hr.2).2.tsum_eq.symm
  · intro hlim
    refine ⟨A, hA, hlim.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact (complexAbelInterior a A hA r hr.1 hr.2).2.tsum_eq

end FourVolumes.AN01
