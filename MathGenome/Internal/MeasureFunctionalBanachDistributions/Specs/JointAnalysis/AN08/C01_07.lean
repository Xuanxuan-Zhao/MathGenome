import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C14DualSeparability

namespace JointAnalysis.AN08.C01_07.Spec

open ExpandedFA.P1 C04CanonicalMap.Spec TopologicalSpace
universe u v

def separableCriterion : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X],
    IsReflexiveValue 𝕜 X ↔
      ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → SeparableSpace M →
        IsReflexiveValue 𝕜 M

def dualSeparable : Prop :=
  C14DualSeparability.Spec.DualSeparableOfSeparableReflexive.{u,v}

end JointAnalysis.AN08.C01_07.Spec
