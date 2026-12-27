import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C01SequenceSpaces
import Mathlib.Topology.Algebra.Module.Complement

open scoped ENNReal
open ExpandedFA.P1.C01SequenceSpaces
universe u
namespace JointAnalysis.AN08.Absorption.Spec

def absorbLp : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ Z : Submodule 𝕜 (SequenceLp 𝕜 p), Z.ClosedComplemented →
      Nonempty ((SequenceLp 𝕜 p × Z) ≃L[𝕜] SequenceLp 𝕜 p)

def absorbC0 : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜], ∀ Z : Submodule 𝕜 (SequenceC0 𝕜),
    Z.ClosedComplemented → Nonempty ((SequenceC0 𝕜 × Z) ≃L[𝕜] SequenceC0 𝕜)

end JointAnalysis.AN08.Absorption.Spec
