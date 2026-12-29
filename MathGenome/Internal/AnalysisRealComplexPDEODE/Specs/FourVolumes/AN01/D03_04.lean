import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D03_01

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def realAbel_of_cesaro : Prop :=
  ∀ (a : ℕ → ℝ) (S : ℝ), RealSeriesCesaroHasSum a S → RealAbelHasSumValue a S

def complexAbel_of_cesaro : Prop :=
  ∀ (a : ℕ → ℂ) (S : ℂ), ComplexSeriesCesaroHasSum a S → ComplexAbelHasSumValue a S

end Specs.FourVolumes.AN01
