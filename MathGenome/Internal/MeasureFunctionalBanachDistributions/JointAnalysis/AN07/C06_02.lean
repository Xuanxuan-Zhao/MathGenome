import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C06_02
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C13ConverseMetric
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C13Subsequences
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C12WeakStarComparison
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C13Embedding

namespace JointAnalysis.AN07.C06_02

open ExpandedFA.P1
universe u v

theorem metrizableIffSeparable : Spec.metrizableIffSeparable.{u,v} :=
  C13ConverseMetric.dual_ball_weakStar_metrizable_iff_separable

theorem weakStarSubsequence : Spec.weakStarSubsequence.{u,v} :=
  C13Subsequences.weakStar_subsequence

theorem weakEqWeakStarIff : Spec.weakEqWeakStarIff.{u,v} := by
  intro 𝕜 E _ _ _ _
  exact eq_comm.trans (C12WeakStarComparison.weakStar_eq_weak_iff_surjective 𝕜 E)

theorem weakEmbedding : Spec.weakEmbedding.{u,v} :=
  C13Embedding.canonicalEvaluation_weak_embedding

end JointAnalysis.AN07.C06_02
