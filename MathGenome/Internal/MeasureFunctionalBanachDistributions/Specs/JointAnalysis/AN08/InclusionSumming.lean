import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_05
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

open MeasureTheory
universe u
namespace JointAnalysis.AN08.Summing.Spec

def toLp_summingType : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] [SecondCountableTopology 𝕜] {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 ≤ p),
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    let j := ContinuousMap.toLp (E := 𝕜) (ENNReal.ofReal p) μ 𝕜
    AbsolutelySumming p j ∧ piNorm p j ≤ 1

end JointAnalysis.AN08.Summing.Spec
