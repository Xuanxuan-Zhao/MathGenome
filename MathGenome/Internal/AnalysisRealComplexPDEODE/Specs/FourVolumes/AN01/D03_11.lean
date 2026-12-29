import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D03_01

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def littlewoodReal : Prop :=
  ∀ (a : ℕ → ℝ) (S M : ℝ), RealAbelHasSumValue a S → 0 ≤ M →
    (∀ n : ℕ, 1 ≤ n → -M ≤ (n : ℝ) * a n) → RealSeriesHasSum a S

def littlewoodComplex : Prop :=
  ∀ (a : ℕ → ℂ) (S : ℂ) (M : ℝ), ComplexAbelHasSumValue a S → 0 ≤ M →
    (∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ M / (n : ℝ)) → ComplexSeriesHasSum a S

end Specs.FourVolumes.AN01
