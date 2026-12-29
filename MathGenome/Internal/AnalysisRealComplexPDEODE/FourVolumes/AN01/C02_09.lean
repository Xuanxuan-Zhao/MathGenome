import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Series

open SingleVariableAnalysis

namespace FourVolumes.AN01

theorem realSummationParts :
  ∀ (a b : ℕ → ℝ) (p q : ℕ), p ≤ q →
    (∑ n ∈ Finset.Icc p q, a n * b n) =
      realPartialSum a q * b q - realPrefix a p * b p +
        ∑ n ∈ Finset.Ico p q, realPartialSum a n * (b n - b (n + 1)) :=
  SingleVariableAnalysis.summation_parts

theorem realDirichlet :
  ∀ (a : ℕ → ℝ) (b : ℕ → ℝ),
    (∃ M : ℝ, ∀ n, |realPartialSum a n| ≤ M) →
    (Monotone b ∨ Antitone b) → RealSequenceConverges b 0 →
    RealSeriesConverges (fun n => a n * b n) :=
  SingleVariableAnalysis.real_dirichlet

theorem realAbel :
  ∀ (a : ℕ → ℝ) (b : ℕ → ℝ), RealSeriesConverges a →
    (Monotone b ∨ Antitone b) → (∃ M : ℝ, ∀ n, |b n| ≤ M) →
    RealSeriesConverges (fun n => a n * b n) :=
  SingleVariableAnalysis.real_abel

theorem realMertens :
  ∀ (a b : ℕ → ℝ) (A B : ℝ),
    RealSeriesAbsolutelyConverges a → RealSeriesHasSum a A →
    RealSeriesHasSum b B → RealSeriesHasSum (realCauchyProduct a b) (A * B) :=
  SingleVariableAnalysis.real_mertens

theorem realCauchyProductAbsolute :
  ∀ (a b : ℕ → ℝ),
    RealSeriesAbsolutelyConverges a → RealSeriesAbsolutelyConverges b →
    RealSeriesAbsolutelyConverges (realCauchyProduct a b) :=
  SingleVariableAnalysis.real_cauchyProduct_absolute

theorem complexSummationParts :
  ∀ (a b : ℕ → ℂ) (p q : ℕ), p ≤ q →
    (∑ n ∈ Finset.Icc p q, a n * b n) =
      complexPartialSum a q * b q - complexPrefix a p * b p +
        ∑ n ∈ Finset.Ico p q, complexPartialSum a n * (b n - b (n + 1)) :=
  SingleVariableAnalysis.summation_parts

theorem complexDirichlet :
  ∀ (a : ℕ → ℂ) (b : ℕ → ℝ),
    (∃ M : ℝ, ∀ n, ‖complexPartialSum a n‖ ≤ M) →
    (Monotone b ∨ Antitone b) → RealSequenceConverges b 0 →
    ComplexSeriesConverges (fun n => a n * (b n : ℂ)) :=
  SingleVariableAnalysis.complex_dirichlet

theorem complexAbel :
  ∀ (a : ℕ → ℂ) (b : ℕ → ℝ), ComplexSeriesConverges a →
    (Monotone b ∨ Antitone b) → (∃ M : ℝ, ∀ n, |b n| ≤ M) →
    ComplexSeriesConverges (fun n => a n * (b n : ℂ)) :=
  SingleVariableAnalysis.complex_abel

theorem complexMertens :
  ∀ (a b : ℕ → ℂ) (A B : ℂ),
    ComplexSeriesAbsolutelyConverges a → ComplexSeriesHasSum a A →
    ComplexSeriesHasSum b B → ComplexSeriesHasSum (complexCauchyProduct a b) (A * B) :=
  SingleVariableAnalysis.complex_mertens

theorem complexCauchyProductAbsolute :
  ∀ (a b : ℕ → ℂ),
    ComplexSeriesAbsolutelyConverges a → ComplexSeriesAbsolutelyConverges b →
    ComplexSeriesAbsolutelyConverges (complexCauchyProduct a b) :=
  SingleVariableAnalysis.complex_cauchyProduct_absolute

end FourVolumes.AN01
