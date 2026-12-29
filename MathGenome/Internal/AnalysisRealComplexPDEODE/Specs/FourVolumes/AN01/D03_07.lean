import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D03_06

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def realSeriesHasSum_of_cesaro_coeffBound : Prop :=
  ∀ (a : ℕ → ℝ) (S : ℝ) (M : ℝ), RealSeriesCesaroHasSum a S →
    (∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ M / (n : ℝ)) → RealSeriesHasSum a S

def complexSeriesHasSum_of_cesaro_coeffBound : Prop :=
  ∀ (a : ℕ → ℂ) (S : ℂ) (M : ℝ), ComplexSeriesCesaroHasSum a S →
    (∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ M / (n : ℝ)) → ComplexSeriesHasSum a S

end Specs.FourVolumes.AN01
