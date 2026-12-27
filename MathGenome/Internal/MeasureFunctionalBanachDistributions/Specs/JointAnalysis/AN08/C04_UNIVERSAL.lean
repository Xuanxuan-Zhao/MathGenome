import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Supplements.BanachStone
import Mathlib.Topology.UnitInterval

namespace JointAnalysis.AN08.Universal.Spec
open ExpandedFA.Supplements

universe u v

/-- The chapter's embedding convention includes closed range. -/
def banachMazur : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X],
    ∃ J : X →ₗᵢ[𝕜] C(unitInterval, 𝕜), IsClosed (Set.range J)

def realClassification : Prop := BanachStone.Spec.RealClassification.{u,v}

def complexClassification : Prop := BanachStone.Spec.ComplexClassification.{u,v}

def converse : Prop := BanachStone.Spec.Converse.{u,v}

end JointAnalysis.AN08.Universal.Spec
