import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D03_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.GeometricSquare
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.AbsoluteSums

open SingleVariableAnalysis

namespace FourVolumes.AN01

private theorem geometricMass (r : ℝ) (hr : 0 < r) (h1 : r < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * r^n) ((1 - r)^2)⁻¹ := by
  obtain ⟨hs, ha⟩ := realGeometricSquare r (by rwa [abs_of_pos hr])
  exact (realSeriesHasSum_iff_hasSum_of_absolute _ _ ha).mp hs

theorem cesaroWeightMass (r : ℝ) (hr : 0 < r) (h1 : r < 1) :
    (∀ n : ℕ, 0 ≤ (1 - r)^2 * ((n : ℝ) + 1) * r^n) ∧
    HasSum (fun n : ℕ => (1 - r)^2 * ((n : ℝ) + 1) * r^n) 1 := by
  refine ⟨fun n => by positivity, ?_⟩
  have h := (geometricMass r hr h1).mul_left ((1 - r)^2)
  rw [mul_inv_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr h1.ne'))] at h
  exact h.congr_fun fun n => mul_assoc _ _ _

private theorem shiftSeries {K : Type} [NormedField K] (a : ℕ → K) (x : K) {S : K}
    (h : HasSum (fun n : ℕ => (∑ k ∈ Finset.range (n+1), a k) * x^n) S) :
    HasSum (fun n => a n * x^n) ((1 - x) * S) := by
  have hp : HasSum (fun n : ℕ => (∑ k ∈ Finset.range n, a k) * x^n) (x * S) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, zero_mul, sub_zero]
    apply (h.mul_left x).congr_fun
    intro n
    rw [pow_succ]
    ring
  rw [sub_mul, one_mul]
  apply (h.sub hp).congr_fun
  intro n
  rw [Finset.sum_range_succ]
  ring

private theorem weightedMeans {K : Type} [NormedField K] [CompleteSpace K]
    (m : ℕ → K) (hm : ∃ C : ℝ, ∀ n, ‖m n‖ ≤ C)
    (r : ℝ) (hr : 0 < r) (h1 : r < 1) (x : K) (hx : ‖x‖ = r)
    (hn : ∀ n : ℕ, ‖(n : K) + 1‖ = (n : ℝ) + 1) :
    Summable (fun n : ℕ => ((n : K) + 1) * m n * x^n) := by
  obtain ⟨C, hC⟩ := hm
  apply Summable.of_norm_bounded ((geometricMass r hr h1).summable.mul_right C)
  intro n
  rw [norm_mul, norm_mul, norm_pow, hx, hn, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (hC n) (by positivity)

theorem realCesaroWeights :
  ∀ (a : ℕ → ℝ), (∃ C : ℝ, ∀ n, ‖realSeriesCesaroMean a n‖ ≤ C) →
    ∀ r : ℝ, 0 < r → r < 1 →
    RealSeriesAbsolutelyConverges (fun n => ((n : ℝ) + 1) * realSeriesCesaroMean a n * r^n) ∧
    RealSeriesAbsolutelyConverges (fun n => realPartialSum a n * r^n) ∧
    RealSeriesAbsolutelyConverges (fun n => a n * r^n) ∧
    RealSeriesHasSum (fun n => a n * r^n)
      ((1 - r)^2 * ∑' n : ℕ, ((n : ℝ) + 1) * realSeriesCesaroMean a n * r^n) := by
  intro a hm r hr h1
  have hn : ∀ n : ℕ, ‖(n : ℝ) + 1‖ = (n : ℝ) + 1 := by
    intro n
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have ht := weightedMeans _ hm r hr h1 r (by rw [Real.norm_eq_abs, abs_of_pos hr]) hn
  have hs := shiftSeries (realPartialSum a) r (ht.hasSum.congr_fun (by
    intro n
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [realSeriesCesaroMean_eq, mul_inv_cancel_left₀ hne]))
  have ha := shiftSeries a r hs
  have habs := (realAbsolute_iff_summable_norm _).mpr ha.summable.norm
  refine ⟨(realAbsolute_iff_summable_norm _).mpr ht.norm,
    (realAbsolute_iff_summable_norm _).mpr hs.summable.norm, habs,
    (realSeriesHasSum_iff_hasSum_of_absolute _ _ habs).mpr ?_⟩
  rw [pow_two, mul_assoc]
  exact ha

theorem complexCesaroWeights :
  ∀ (a : ℕ → ℂ), (∃ C : ℝ, ∀ n, ‖complexSeriesCesaroMean a n‖ ≤ C) →
    ∀ r : ℝ, 0 < r → r < 1 →
    ComplexSeriesAbsolutelyConverges (fun n => ((n : ℂ) + 1) * complexSeriesCesaroMean a n * (r : ℂ)^n) ∧
    ComplexSeriesAbsolutelyConverges (fun n => complexPartialSum a n * (r : ℂ)^n) ∧
    ComplexSeriesAbsolutelyConverges (fun n => a n * (r : ℂ)^n) ∧
    ComplexSeriesHasSum (fun n => a n * (r : ℂ)^n)
      ((1 - (r : ℂ))^2 * ∑' n : ℕ, ((n : ℂ) + 1) * complexSeriesCesaroMean a n * (r : ℂ)^n) := by
  intro a hm r hr h1
  have hn : ∀ n : ℕ, ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    intro n
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have ht := weightedMeans _ hm r hr h1 (r : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]) hn
  have hs := shiftSeries (complexPartialSum a) (r : ℂ) (ht.hasSum.congr_fun (by
    intro n
    have hne : (n : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
    rw [complexSeriesCesaroMean_eq, mul_inv_cancel_left₀ hne]))
  have ha := shiftSeries a (r : ℂ) hs
  have habs := (complexAbsolute_iff_summable_norm _).mpr ha.summable.norm
  refine ⟨(complexAbsolute_iff_summable_norm _).mpr ht.norm,
    (complexAbsolute_iff_summable_norm _).mpr hs.summable.norm, habs,
    (complexSeriesHasSum_iff_hasSum_of_absolute _ _ habs).mpr ?_⟩
  rw [pow_two, mul_assoc]
  exact ha

end FourVolumes.AN01
