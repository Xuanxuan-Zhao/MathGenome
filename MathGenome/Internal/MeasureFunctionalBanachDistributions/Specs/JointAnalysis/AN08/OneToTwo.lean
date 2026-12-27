import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_05
import Mathlib.Analysis.Normed.Lp.lpSpace

namespace JointAnalysis.AN08.Summing.Spec

/-- The inclusion preserves every coordinate, with index zero for the first. -/
def oneToTwo : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜],
    ∃ T : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] lp (fun _ : ℕ => 𝕜) 2,
      (∀ x j, T x j = x j) ∧ AbsolutelySumming 1 T

end JointAnalysis.AN08.Summing.Spec
