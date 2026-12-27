import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SummingWeakCompact
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SummingWeakLimit
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace JointAnalysis.AN08.Summing.Spec
universe u v

def weakCompactAndConvergenceType : Prop :=
  weakCompactType.{u,v} ∧ tendsto_of_weakType.{u,v}

def notSummingIdType : Prop :=
  ∀ (𝕜 : Type) (X : Type u) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {p : ℝ}, 1 ≤ p →
    ¬ FiniteDimensional 𝕜 X → ¬ AbsolutelySumming p (ContinuousLinearMap.id 𝕜 X)

end JointAnalysis.AN08.Summing.Spec
