import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D03_01

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def realSeriesHasSum_implies_cesaro : Prop :=
  ∀ (a : ℕ → ℝ) (S : ℝ), RealSeriesHasSum a S → RealSeriesCesaroHasSum a S

def complexSeriesHasSum_implies_cesaro : Prop :=
  ∀ (a : ℕ → ℂ) (S : ℂ), ComplexSeriesHasSum a S → ComplexSeriesCesaroHasSum a S

end Specs.FourVolumes.AN01
