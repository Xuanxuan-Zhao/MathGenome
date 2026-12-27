import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakModels
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C14Goldstine
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C14BallCharacterization

namespace JointAnalysis.AN07.C06_03.Spec

open ExpandedFA.P1 C12DualPairSpec C04CanonicalMap.Spec
universe u v

/-- The σ(E″, E′) closure of the canonical image of the closed unit ball
is the closed bidual unit ball, without assuming completeness. -/
def goldstine : Prop := C14Goldstine.Spec.Density.{u,v}

/-- For Banach spaces, surjectivity of evaluation is equivalent to
σ(E, E′) compactness of the closed unit ball. -/
def reflexive_iff_weakCompact_unitBall : Prop :=
  C14BallCharacterization.Spec.ReflexiveIffCompactBall.{u,v}

/-- Boundedness refers to the norm, while both topological predicates use σ(E, E′). -/
def weakCompact_of_bounded_closed : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
    IsReflexiveValue 𝕜 E → ∀ A : Set E, Bornology.IsBounded A →
      @IsClosed E (DualPairTopologyValue 𝕜 E (E →L[𝕜] 𝕜) (topDualPairing 𝕜 E)) A →
      @IsCompact E (DualPairTopologyValue 𝕜 E (E →L[𝕜] 𝕜) (topDualPairing 𝕜 E)) A

end JointAnalysis.AN07.C06_03.Spec
