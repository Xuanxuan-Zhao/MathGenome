import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D03_01

open SingleVariableAnalysis Filter
open scoped Topology

namespace Specs.FourVolumes.AN01

def realTauber : Prop :=
  ∀ (a : ℕ → ℝ) (S : ℝ), RealAbelHasSumValue a S →
    Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 0) →
    Tendsto (realPartialSum a) atTop (𝓝 S)

def complexTauber : Prop :=
  ∀ (a : ℕ → ℂ) (S : ℂ), ComplexAbelHasSumValue a S →
    Tendsto (fun n : ℕ => (n : ℂ) * a n) atTop (𝓝 0) →
    Tendsto (complexPartialSum a) atTop (𝓝 S)

end Specs.FourVolumes.AN01
