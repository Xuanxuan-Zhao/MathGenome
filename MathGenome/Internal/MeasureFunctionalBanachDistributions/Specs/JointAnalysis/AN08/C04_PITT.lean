import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PittBlocks
import Mathlib.Analysis.Normed.Operator.Compact.Basic

open scoped ENNReal
open ExpandedFA.P1.C01SequenceSpaces
universe u
namespace JointAnalysis.AN08.Pitt.Spec

/-- Pitt's theorem for real or complex sequence spaces. -/
def compact : Prop :=
  ∀ (K : Type u) [RCLike K] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
    q < p → p ≠ ∞ → ∀ T : SequenceLp K p →L[K] SequenceLp K q, IsCompactOperator T

end JointAnalysis.AN08.Pitt.Spec
