import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Series
import MathGenome.SingleVariableAnalysis.PowerSeries

open SingleVariableAnalysis Filter
open scoped Topology

namespace FourVolumes.AN01

theorem abelUnitEndpoint (a : ℕ → ℝ) (S : ℝ) (h : RealSeriesHasSum a S) :
    (∀ t : ℝ, 0 ≤ t → t < 1 →
      RealSeriesAbsolutelyConverges (fun n => a n * t ^ n) ∧
      RealSeriesHasSum (fun n => a n * t ^ n) (∑' n, a n * t ^ n)) ∧
    Tendsto (fun t : ℝ => ∑' n, a n * t ^ n) (𝓝[<] 1) (𝓝 S) := by
  refine ⟨?_, real_abel_endpoint a S h⟩
  intro t ht ht'
  have htSum := real_abel_interior a S h t ht ht'
  change RealSeriesAbsolutelyConverges (fun n => a n * (t - 0) ^ n) ∧
    RealSeriesHasSum (fun n => a n * (t - 0) ^ n) _ at htSum
  simpa only [sub_zero] using htSum

theorem abelLeftEndpoint (a : ℕ → ℝ) (R S : ℝ) (hR : 0 < R)
    (h : RealSeriesHasSum (fun n => a n * (-R) ^ n) S) :
    (∀ x : ℝ, -R < x → x ≤ 0 →
      RealSeriesAbsolutelyConverges (fun n => a n * x ^ n) ∧
      RealSeriesHasSum (fun n => a n * x ^ n) (∑' n, a n * x ^ n)) ∧
    Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[>] (-R)) (𝓝 S) := by
  obtain ⟨interior, endpoint⟩ := abelUnitEndpoint _ S h
  have term (x : ℝ) (n : ℕ) :
      a n * (-R) ^ n * (-x / R) ^ n = a n * x ^ n := by
    rw [mul_assoc, ← mul_pow, show -R * (-x / R) = x by
      rw [← mul_div_assoc, neg_mul_neg, mul_div_cancel_left₀ _ hR.ne']]
  have below (x : ℝ) (hx : -R < x) : -x / R < 1 :=
    (div_lt_one hR).mpr (neg_lt.mp hx)
  constructor
  · intro x hx hx'
    simpa only [term] using
      interior (-x / R) (div_nonneg (neg_nonneg.mpr hx') hR.le) (below x hx)
  · have approach : Tendsto (fun x : ℝ => -x / R) (𝓝[>] (-R)) (𝓝[<] 1) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa only [neg_neg, div_self hR.ne'] using
          ((continuous_neg.div_const R).tendsto (-R)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using below x hx
    simpa only [Function.comp_def, term] using endpoint.comp approach

end FourVolumes.AN01
