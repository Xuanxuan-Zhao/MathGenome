import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_CANONICAL

open scoped ENNReal Topology
open Filter ExpandedFA.P1.C01SequenceSpaces
universe u
namespace JointAnalysis.AN08.Pitt.Spec

/-- The first N coordinates have indices less than N. A common increasing
sequence of endpoints works for both the domain and the range blocks. -/
def blocks : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
    q < p → p ≠ ∞ →
    ∀ (T : SequenceLp 𝕜 p →L[𝕜] SequenceLp 𝕜 q)
      (P : ℕ → SequenceLp 𝕜 p →L[𝕜] SequenceLp 𝕜 p),
    (∀ n x i, P n x i = if i < n then x i else 0) →
    ¬ Tendsto (fun n => ‖T.comp (ContinuousLinearMap.id 𝕜 _ - P n)‖) atTop (𝓝 0) →
    ∃ (a : ℝ) (N : ℕ → ℕ) (x : ℕ → SequenceLp 𝕜 p) (y : ℕ → SequenceLp 𝕜 q),
      0 < a ∧ StrictMono N ∧
      (∀ j, ‖x j‖ = 1 ∧ (∀ i, i ∉ Set.Ico (N j) (N (j+1)) → x j i = 0) ∧
        a ≤ ‖y j‖ ∧ ∀ i, y j i = if i ∈ Set.Ico (N j) (N (j+1)) then T (x j) i else 0) ∧
      Summable (fun j => ‖T (x j) - y j‖)

end JointAnalysis.AN08.Pitt.Spec
