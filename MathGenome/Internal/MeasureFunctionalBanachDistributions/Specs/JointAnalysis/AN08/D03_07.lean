import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NormingSet
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_05

open MeasureTheory
namespace JointAnalysis.AN08.Pietsch.Spec
universe u v

def domination : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y]
    {K : Set (WeakDual 𝕜 X)} [MeasurableSpace K] [BorelSpace K],
    NormingSet.Spec.normingValue K → ∀ {p : ℝ}, 1 ≤ p → ∀ T : X →L[𝕜] Y,
    (Summing.Spec.AbsolutelySumming p T ↔
      ∃ c : ℝ, ∃ μ : Measure K, NormingSet.Spec.dominationValue K T p c μ) ∧
    (Summing.Spec.AbsolutelySumming p T →
      IsLeast {c : ℝ | ∃ μ : Measure K, NormingSet.Spec.dominationValue K T p c μ}
        (Summing.Spec.piNorm p T))

def fullBall : Prop := NormingSet.Spec.fullBall.{0,u}

end JointAnalysis.AN08.Pietsch.Spec
