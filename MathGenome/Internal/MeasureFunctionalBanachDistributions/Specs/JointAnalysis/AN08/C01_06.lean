import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C06_08
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.Schur

namespace JointAnalysis.AN08.C01_06.Spec
open Filter Topology ExpandedFA.P1.C01SequenceSpaces ExpandedFA.P1.Schur
universe u

def sphere : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜],
    let E := SequenceLp 𝕜 1
    toWeakSpace 𝕜 E 0 ∈ closure (toWeakSpace 𝕜 E '' {x : E | ‖x‖ = 1}) ∧
    ¬ ∃ s : ℕ → E, (∀ n, ‖s n‖ = 1) ∧
      Tendsto (fun n => toWeakSpace 𝕜 E (s n)) atTop (𝓝 (toWeakSpace 𝕜 E 0))

/-- The first n vectors have indices 0 through n-1. -/
def partialSums : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜],
    let s := c0PartialSums (𝕜 := 𝕜)
    (∀ n, ‖s n‖ ≤ 1) ∧ WeakCauchy 𝕜 s ∧
      ¬ ∃ l : SequenceC0 𝕜, WeakConverges 𝕜 s l

end JointAnalysis.AN08.C01_06.Spec
