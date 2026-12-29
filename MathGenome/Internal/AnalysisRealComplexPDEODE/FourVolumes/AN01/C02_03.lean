import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Series

open SingleVariableAnalysis

namespace FourVolumes.AN01

theorem realSeriesTailCriterion :
  ∀ a : ℕ → ℝ,
    RealSeriesConverges a ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ p,
        |∑ n ∈ Finset.Icc p q, a n| < ε :=
  real_series_cauchy_criterion

theorem realSeriesTermLimit :
  ∀ a : ℕ → ℝ,
    RealSeriesConverges a → RealSequenceConverges a 0 :=
  real_series_term_limit

theorem realAbsoluteConvergence :
  ∀ a : ℕ → ℝ,
    RealSeriesAbsolutelyConverges a → RealSeriesConverges a :=
  real_absolute_converges

theorem realAbsoluteRemainder :
  ∀ a : ℕ → ℝ,
    ∀ S : ℝ, RealSeriesAbsolutelyConverges a → RealSeriesHasSum a S →
      ∀ N : ℕ, ∃ A : ℝ, RealSeriesHasSum (fun n => |a (n + N)|) A ∧
        |S - realPrefix a N| ≤ A := by
  intro a S ha hS N
  obtain ⟨T, A, hT, hA, hbound⟩ := real_absolute_tails a ha N
  have heq : T = S - realPrefix a N :=
    real_series_sum_unique _ _ _ hT (real_series_tail_hasSum a S hS N)
  rw [heq] at hbound
  exact ⟨A, hA, hbound⟩

theorem complexSeriesTailCriterion :
  ∀ a : ℕ → ℂ,
    ComplexSeriesConverges a ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ p,
        ‖∑ n ∈ Finset.Icc p q, a n‖ < ε :=
  complex_series_cauchy_criterion

theorem complexSeriesTermLimit :
  ∀ a : ℕ → ℂ,
    ComplexSeriesConverges a → ComplexSequenceConverges a 0 :=
  complex_series_term_limit

theorem complexAbsoluteConvergence :
  ∀ a : ℕ → ℂ,
    ComplexSeriesAbsolutelyConverges a → ComplexSeriesConverges a :=
  complex_absolute_converges

theorem complexAbsoluteRemainder :
  ∀ a : ℕ → ℂ,
    ∀ S : ℂ, ComplexSeriesAbsolutelyConverges a → ComplexSeriesHasSum a S →
      ∀ N : ℕ, ∃ A : ℝ, RealSeriesHasSum (fun n => ‖a (n + N)‖) A ∧
        ‖S - complexPrefix a N‖ ≤ A := by
  intro a S ha hS N
  obtain ⟨T, A, hT, hA, hbound⟩ := complex_absolute_tails a ha N
  have heq : T = S - complexPrefix a N :=
    complex_series_sum_unique _ _ _ hT (complex_series_tail_hasSum a S hS N)
  rw [heq] at hbound
  exact ⟨A, hA, hbound⟩

end FourVolumes.AN01
