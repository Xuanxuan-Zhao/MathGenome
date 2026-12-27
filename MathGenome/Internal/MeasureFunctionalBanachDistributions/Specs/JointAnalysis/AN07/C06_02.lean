import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakModels
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C13ConverseMetric
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C13Subsequences
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C13Embedding

namespace JointAnalysis.AN07.C06_02.Spec

open ExpandedFA.P1 C12WeakStar.Spec C04CanonicalMap.Spec
universe u v

/-- Relative σ(E′,E) on the closed operator-norm unit ball versus norm separability. -/
def metrizableIffSeparable : Prop := C13ConverseMetric.Spec.Characterization.{u,v}

/-- Boundedness in operator norm and convergence in σ(E′,E). -/
def weakStarSubsequence : Prop := C13Subsequences.Spec.SubsequenceConvergence.{u,v}

/-- Compare σ(E′,E″) and σ(E′,E) on the entire dual. -/
def weakEqWeakStarIff : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E],
    DualWeakTopologyValue 𝕜 E = WeakStarTopologyValue 𝕜 E ↔
      Function.Surjective (CanonicalEvaluationValue 𝕜 E)

/-- J embeds (E,σ(E,E′)) into (E″,σ(E″,E′)). -/
def weakEmbedding : Prop := C13Embedding.Spec.WeakEmbedding.{u,v}

end JointAnalysis.AN07.C06_02.Spec
