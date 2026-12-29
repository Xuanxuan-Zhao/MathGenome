import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D03_01

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def realSeriesHasSum_of_cesaro_slowOscillation : Prop :=
  ∀ (a : ℕ → ℝ) (S : ℝ), RealSeriesCesaroHasSum a S →
    (∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 1 < L ∧ ∃ N : ℕ,
      ∀ n k : ℕ, N ≤ n → n ≤ k → (k : ℝ) ≤ L * n →
        ‖realPartialSum a k - realPartialSum a n‖ ≤ ε) →
    RealSeriesHasSum a S

def complexSeriesHasSum_of_cesaro_slowOscillation : Prop :=
  ∀ (a : ℕ → ℂ) (S : ℂ), ComplexSeriesCesaroHasSum a S →
    (∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 1 < L ∧ ∃ N : ℕ,
      ∀ n k : ℕ, N ≤ n → n ≤ k → (k : ℝ) ≤ L * n →
        ‖complexPartialSum a k - complexPartialSum a n‖ ≤ ε) →
    ComplexSeriesHasSum a S

end Specs.FourVolumes.AN01
