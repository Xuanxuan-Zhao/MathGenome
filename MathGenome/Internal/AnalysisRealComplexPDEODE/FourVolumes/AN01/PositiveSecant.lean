import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.AbsoluteSums
import Mathlib.Algebra.Ring.GeomSum

open SingleVariableAnalysis Filter
open scoped Topology

namespace FourVolumes.AN01

private theorem powerSummable (a : ℕ → ℝ) (R : ℝ) (hR : 0 < R) (ha : ∀ n, 0 ≤ a n)
    (hs : RealSeriesConverges (fun n => a n * R ^ n))
    (x : ℝ) (hx : 0 ≤ x) (h : x ≤ R) : Summable (fun n => a n * x ^ n) := by
  obtain ⟨S, hS⟩ := hs
  have hsum := real_nonnegative_hasSum_of_series (fun n => a n * R ^ n)
    (fun n => mul_nonneg (ha n) (pow_nonneg hR.le n)) S hS
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (ha n) (pow_nonneg hx n))
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h n) (ha n)) hsum.summable

theorem positivePowerSeries_hasSum (a : ℕ → ℝ) (R : ℝ) (hR : 0 < R) (ha : ∀ n, 0 ≤ a n)
    (hs : RealSeriesConverges (fun n => a n * R ^ n))
    (x : ℝ) (hx : 0 ≤ x) (h : x ≤ R) :
    RealSeriesHasSum (fun n => a n * x ^ n) (∑' n, a n * x ^ n) :=
  real_series_hasSum_of_hasSum _ _ (powerSummable a R hR ha hs x hx h).hasSum

theorem positiveSecant_hasSum (a : ℕ → ℝ) (R : ℝ) (hR : 0 < R) (ha : ∀ n, 0 ≤ a n)
    (hs : RealSeriesConverges (fun n => a n * R ^ n))
    (x : ℝ) (hx : 0 ≤ x) (h : x < R) :
    RealSeriesHasSum (fun n => a n * ∑ j ∈ Finset.range n, x ^ j * R ^ (n - 1 - j))
      (((∑' n, a n * R ^ n) - (∑' n, a n * x ^ n)) / (R - x)) := by
  have hr := (powerSummable a R hR ha hs R hR.le le_rfl).hasSum
  have ht := (powerSummable a R hR ha hs x hx h.le).hasSum
  apply real_series_hasSum_of_hasSum
  have heq : (fun n => a n * ∑ j ∈ Finset.range n, x ^ j * R ^ (n - 1 - j)) =
      (fun n => (a n * R ^ n - a n * x ^ n) / (R - x)) := by
    funext n
    rw [eq_div_iff (sub_pos.mpr h).ne', mul_assoc, geom_sum₂_comm x R,
      geom_sum₂_mul, mul_sub]
  rw [heq]
  exact (hr.sub ht).div_const _

private theorem secantDiagonal (a : ℕ → ℝ) (R : ℝ) (n : ℕ) :
    a n * (∑ j ∈ Finset.range n, R ^ j * R ^ (n - 1 - j)) = n * a n * R ^ (n - 1) := by
  have heq : (∑ j ∈ Finset.range n, R ^ j * R ^ (n - 1 - j)) =
      ∑ _j ∈ Finset.range n, R ^ (n - 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))]
  rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_comm (a n)]

theorem positiveSecant_bounds (a : ℕ → ℝ) (R : ℝ) (hR : 0 < R) (ha : ∀ n, 0 ≤ a n)
    (x : ℝ) (hx : 0 ≤ x) (h : x ≤ R) (n : ℕ) :
    0 ≤ a n * (∑ j ∈ Finset.range n, x ^ j * R ^ (n - 1 - j)) ∧
    a n * (∑ j ∈ Finset.range n, x ^ j * R ^ (n - 1 - j)) ≤ n * a n * R ^ (n - 1) := by
  constructor
  · exact mul_nonneg (ha n) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (pow_nonneg hx j) (pow_nonneg hR.le _))
  · rw [← secantDiagonal a R n]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h j) (pow_nonneg hR.le _)) (ha n)

theorem positiveSecant_tendsto (a : ℕ → ℝ) (R : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ => a n * ∑ j ∈ Finset.range n, x ^ j * R ^ (n - 1 - j))
      (𝓝[<] R) (𝓝 (n * a n * R ^ (n - 1))) := by
  rw [← secantDiagonal a R n]
  have hc : Continuous (fun x : ℝ => a n * ∑ j ∈ Finset.range n, x ^ j * R ^ (n - 1 - j)) := by
    fun_prop
  exact (hc.tendsto R).mono_left nhdsWithin_le_nhds

end FourVolumes.AN01
