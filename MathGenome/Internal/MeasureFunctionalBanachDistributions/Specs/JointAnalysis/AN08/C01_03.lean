import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakModels
import Mathlib.Analysis.Normed.Module.RCLike.Basic

namespace JointAnalysis.AN08.C01_03.Spec

open ExpandedFA.P1
universe u v

/-- A real value at a maximizing point gives a finite attained supremum. -/
def weakCompact_iff_attainment : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (A : Set X),
    A.Nonempty → @IsClosed X (C12DualPairSpec.DualPairTopologyValue 𝕜 X (X →L[𝕜] 𝕜) (topDualPairing 𝕜 X)) A →
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    @IsCompact X (C12DualPairSpec.DualPairTopologyValue 𝕜 X (X →L[𝕜] 𝕜) (topDualPairing 𝕜 X)) A ↔
      ∀ f : X →L[ℝ] ℝ, ∃ a ∈ A, ∀ x ∈ A, f x ≤ f a

def reflexive_iff_norm_attainment : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X],
    C04CanonicalMap.Spec.IsReflexiveValue 𝕜 X ↔
      ∀ f : X →L[𝕜] 𝕜, ∃ x : X, ‖x‖ ≤ 1 ∧ ‖f x‖ = ‖f‖

end JointAnalysis.AN08.C01_03.Spec
