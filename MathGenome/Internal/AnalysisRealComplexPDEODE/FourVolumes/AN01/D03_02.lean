import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D03_01

open SingleVariableAnalysis

namespace FourVolumes.AN01

theorem realSeriesHasSum_implies_cesaro (a : ℕ → ℝ) (S : ℝ)
    (h : RealSeriesHasSum a S) : RealSeriesCesaroHasSum a S :=
  real_ordinary_implies_cesaro a S h

theorem complexSeriesHasSum_implies_cesaro (a : ℕ → ℂ) (S : ℂ)
    (h : ComplexSeriesHasSum a S) : ComplexSeriesCesaroHasSum a S :=
  complex_ordinary_implies_cesaro a S h

end FourVolumes.AN01
