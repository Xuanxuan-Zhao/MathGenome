import Mathlib.Analysis.Normed.Operator.Basic
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NullSequences

universe u v
namespace JointAnalysis.AN08

def NullSpec.DualRepresentation : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (L : NullSequences 𝕜 X →L[𝕜] 𝕜),
    ∃ f : ℕ → X →L[𝕜] 𝕜,
      (∀ j, f j = L.comp (nullSingle 𝕜 X j)) ∧
      Summable (fun j => ‖f j‖) ∧ (∑' j, ‖f j‖) ≤ ‖L‖ ∧
      ∀ v : NullSequences 𝕜 X, Summable (fun j => ‖f j (v.val j)‖) ∧
        HasSum (fun j => f j (v.val j)) (L v)

end JointAnalysis.AN08
