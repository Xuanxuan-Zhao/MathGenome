import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D03_01

open SingleVariableAnalysis Filter
open scoped Topology

-- The term at k = 0 vanishes. The limit at infinity ignores n = 0.
namespace Specs.FourVolumes.AN01

def realTauberAveraged : Prop :=
  ∀ (a : ℕ → ℝ) (S : ℝ), RealAbelHasSumValue a S →
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), (k : ℝ) * a k) / (n : ℝ))
      atTop (𝓝 0) →
    Tendsto (realPartialSum a) atTop (𝓝 S)

def complexTauberAveraged : Prop :=
  ∀ (a : ℕ → ℂ) (S : ℂ), ComplexAbelHasSumValue a S →
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), (k : ℂ) * a k) / (n : ℂ))
      atTop (𝓝 0) →
    Tendsto (complexPartialSum a) atTop (𝓝 S)

end Specs.FourVolumes.AN01
