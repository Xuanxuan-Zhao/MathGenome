import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_SATURATION

open scoped ENNReal
open ExpandedFA.P1.C01SequenceSpaces
universe u
namespace JointAnalysis.AN08.Incomparability.Spec

/-- The chapter's embedding convention, with no complementation requirement. -/
def Embeds (K E F : Type u) [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace K F] : Prop :=
  ∃ Y : Submodule K F, IsClosed (Y : Set F) ∧ Nonempty (E ≃L[K] Y)

def lpPair : Prop :=
  ∀ (K : Type u) [RCLike K] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
    p ≠ ∞ → q ≠ ∞ → p ≠ q →
      ¬ Embeds K (SequenceLp K p) (SequenceLp K q) ∧
      ¬ Embeds K (SequenceLp K q) (SequenceLp K p)

def c0Pair : Prop :=
  ∀ (K : Type u) [RCLike K] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ¬ Embeds K (SequenceC0 K) (SequenceLp K p) ∧
    ¬ Embeds K (SequenceLp K p) (SequenceC0 K)

end JointAnalysis.AN08.Incomparability.Spec
