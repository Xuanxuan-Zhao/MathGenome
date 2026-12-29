import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D03_01
import MathGenome.SingleVariableAnalysis.PowerSeries

open SingleVariableAnalysis Filter
open scoped Topology

namespace FourVolumes.AN01

private theorem realTermAtZero (a : ℕ → ℝ) (x : ℝ) :
    realPowerSeriesTerm a 0 x = fun n => a n * x ^ n := by
  funext n
  simp only [realPowerSeriesTerm, sub_zero]

theorem realAbelEndpoint (a : ℕ → ℝ) (S : ℝ)
    (h : RealSeriesHasSum a S) :
    RealAbelHasSum a S := by
  refine ⟨fun x : ℝ => ∑' n, a n * x ^ n, ?_, real_abel_endpoint a S h⟩
  intro x hx hx1
  simpa only [RealPowerSeriesHasSum, realTermAtZero] using
    (real_abel_interior a S h x hx.le hx1).2

theorem realAbelNegativeEndpoint (a : ℕ → ℝ) (T : ℝ)
    (h : RealSeriesHasSum (fun n => (-1 : ℝ) ^ n * a n) T) :
    (∀ x : ℝ, -1 < x → x < 0 →
      RealSeriesAbsolutelyConverges (fun n => a n * x ^ n) ∧
      RealSeriesHasSum (fun n => a n * x ^ n) (∑' n, a n * x ^ n)) ∧
    Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[>] (-1)) (𝓝 T) := by
  obtain ⟨interior, limit⟩ := real_abel_negative_endpoint a T h
  refine ⟨?_, limit⟩
  intro x hx hx0
  simpa only [RealPowerSeriesAbsolutelyConverges, RealSeriesAbsolutelyConverges,
    RealPowerSeriesHasSum, realTermAtZero] using
    interior x hx hx0.le

private theorem complexTermAtZero (a : ℕ → ℂ) (x : ℂ) :
    complexPowerSeriesTerm a 0 x = fun n => a n * x ^ n := by
  funext n
  simp only [complexPowerSeriesTerm, Complex.ofReal_zero, sub_zero]

theorem complexAbelEndpoint (a : ℕ → ℂ) (S : ℂ)
    (h : ComplexSeriesHasSum a S) :
    ComplexAbelHasSum a S := by
  refine ⟨fun x : ℝ => ∑' n, a n * (x : ℂ) ^ n, ?_, complex_abel_endpoint a S h⟩
  intro x hx hx1
  simpa only [ComplexPowerSeriesHasSum, complexTermAtZero] using
    (complex_abel_interior a S h x hx.le hx1).2

theorem complexAbelNegativeEndpoint (a : ℕ → ℂ) (T : ℂ)
    (h : ComplexSeriesHasSum (fun n => (-1 : ℂ) ^ n * a n) T) :
    (∀ x : ℝ, -1 < x → x < 0 →
      ComplexSeriesAbsolutelyConverges (fun n => a n * (x : ℂ) ^ n) ∧
      ComplexSeriesHasSum (fun n => a n * (x : ℂ) ^ n) (∑' n, a n * (x : ℂ) ^ n)) ∧
    Tendsto (fun x : ℝ => ∑' n, a n * (x : ℂ) ^ n) (𝓝[>] (-1)) (𝓝 T) := by
  obtain ⟨interior, limit⟩ := complex_abel_negative_endpoint a T h
  refine ⟨?_, limit⟩
  intro x hx hx0
  simpa only [ComplexPowerSeriesAbsolutelyConverges, ComplexSeriesAbsolutelyConverges,
    ComplexPowerSeriesHasSum, complexTermAtZero] using
    interior x hx hx0.le

end FourVolumes.AN01
