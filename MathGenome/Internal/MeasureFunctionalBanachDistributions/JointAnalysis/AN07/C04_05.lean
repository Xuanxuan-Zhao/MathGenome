import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C04_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.WeakModels
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C05BidualIsometry
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C05Restriction

namespace JointAnalysis.AN07.C04_05

open ExpandedFA.P1
universe u v w

theorem bidualIsometry : Spec.bidualIsometry.{u,v} := by
  intro 𝕜 E _ _ _
  exact ⟨WeakModels.evaluation 𝕜 E,
    (C05BidualIsometry.canonicalEvaluation_linear_isometry 𝕜 E).2.2⟩

theorem extension : Spec.extension.{u,v} :=
  C05NormExtension.norm_preserving_extension

theorem restrictionIsometry : Spec.restrictionIsometry.{u,v} :=
  C05Restriction.restriction_quotient_isometry

theorem adjointNorm : Spec.adjointNorm.{u,v,w} :=
  C05BidualIsometry.banachTranspose_norm

end JointAnalysis.AN07.C04_05
