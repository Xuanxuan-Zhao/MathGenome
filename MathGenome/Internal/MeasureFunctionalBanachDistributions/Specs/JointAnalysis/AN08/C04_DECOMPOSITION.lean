import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Absorption
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

open scoped ENNReal
open ExpandedFA.P1.C01SequenceSpaces
universe u
namespace JointAnalysis.AN08.Decomposition.Spec

def c0Decomposition : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (Y : Submodule 𝕜 (SequenceC0 𝕜)),
    IsClosed (Y : Set (SequenceC0 𝕜)) → Y.ClosedComplemented →
    ¬ FiniteDimensional 𝕜 Y → Nonempty (Y ≃L[𝕜] SequenceC0 𝕜)

def lpDecomposition : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ Y : Submodule 𝕜 (SequenceLp 𝕜 p), IsClosed (Y : Set (SequenceLp 𝕜 p)) →
      Y.ClosedComplemented → ¬ FiniteDimensional 𝕜 Y →
      Nonempty (Y ≃L[𝕜] SequenceLp 𝕜 p)

end JointAnalysis.AN08.Decomposition.Spec
