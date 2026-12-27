import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.PrimalWeakMetrizable

namespace JointAnalysis.AN08.C01_05.Spec

open ExpandedFA.P1 TopologicalSpace
universe u v

/-- Relative weak topology on the closed norm unit ball, operator norm on the dual. -/
def ball : Prop := PrimalWeakMetrizable.Spec.PrimalCharacterization.{u,v}

/-- Separability is measured before passing to the weak topology. -/
def compact : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [SeparableSpace X] (K : Set X),
    letI : TopologicalSpace X :=
      C12DualPairSpec.DualPairTopologyValue 𝕜 X (X →L[𝕜] 𝕜) (topDualPairing 𝕜 X)
    IsCompact K → MetrizableSpace K

end JointAnalysis.AN08.C01_05.Spec
