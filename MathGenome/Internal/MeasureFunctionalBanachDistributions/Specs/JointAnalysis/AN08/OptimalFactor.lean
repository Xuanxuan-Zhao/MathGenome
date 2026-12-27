import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NormingSet
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.InclusionSumming

open MeasureTheory
namespace JointAnalysis.AN08.Summing.Spec
universe u v

def optimalFactorType : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] [SecondCountableTopology 𝕜]
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (K : Set (WeakDual 𝕜 X)) [MeasurableSpace K] [BorelSpace K]
    (T : X →L[𝕜] Y) {p : ℝ} (μ : Measure K),
    AbsolutelySumming p T →
    ∀ h : NormingSet.Spec.dominationValue K T p (piNorm p T) μ,
    letI : CompactSpace K := isCompact_iff_compactSpace.mp h.1.2.1
    letI : IsProbabilityMeasure μ := h.2.2.2.1
    letI : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by simpa using ENNReal.ofReal_le_ofReal h.2.1⟩
    let j := ContinuousMap.toLp (E := 𝕜) (ENNReal.ofReal p) μ 𝕜
    let F := j.toLinearMap.comp (NormingSet.Spec.evaluationValue K)
    let E := (LinearMap.range F).topologicalClosure
    ∃ U : E →L[𝕜] Y, ‖U‖ = piNorm p T ∧
      ∀ x : X, U ⟨F x, (LinearMap.range F).le_topologicalClosure ⟨x, rfl⟩⟩ = T x

end JointAnalysis.AN08.Summing.Spec
