import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_CANONICAL

open scoped ENNReal
open ExpandedFA.P1.C01SequenceSpaces
universe u
namespace JointAnalysis.AN08.Saturation.Spec

def ComplementedCopies (𝕜 E : Type u) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : Prop :=
  ∀ Y : Submodule 𝕜 E, IsClosed (Y : Set E) → ¬ FiniteDimensional 𝕜 Y →
    ∀ η : ℝ, 0 < η →
      ∃ (Z : Submodule 𝕜 E) (J : E ≃L[𝕜] Z) (P : E →L[𝕜] E),
        Z ≤ Y ∧ IsClosed (Z : Set E) ∧
        ‖J.toContinuousLinearMap‖ * ‖J.symm.toContinuousLinearMap‖ ≤ 1 + η ∧
        LinearMap.range P.toLinearMap = Z ∧ (∀ x, P (P x) = P x) ∧ ‖P‖ ≤ 1 + η

def lpSaturation : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ComplementedCopies 𝕜 (SequenceLp 𝕜 p)

def c0Saturation : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜], ComplementedCopies 𝕜 (SequenceC0 𝕜)

end JointAnalysis.AN08.Saturation.Spec
