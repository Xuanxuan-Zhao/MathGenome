import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Approximable
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_CANONICAL

noncomputable section
open Filter Topology
namespace JointAnalysis.AN08.SlowDiagonal
open ExpandedFA.P1.C01SequenceSpaces
abbrev H (K : Type) [RCLike K] := SequenceLp K 2
def units (K : Type) [RCLike K] (n : ℕ) (i : Fin n) : H K :=
  lp.single 2 i.val 1
def weight (i : ℕ) : ℝ := (Real.sqrt (Real.log ((i : ℝ) + 2)))⁻¹

namespace Spec
open Summing.Spec

def weakUnits : Prop :=
  ∀ (K : Type) [RCLike K] (p : ℝ), 1 ≤ p → ∀ n : ℕ, 0 < n →
    weakNorm K p (units K n) = (n : ℝ) ^ max (1 / p - 1 / 2) 0

def exampleOperator : Prop :=
  ∀ (K : Type) [RCLike K], ∃ (T : H K →L[K] H K) (F : ℕ → H K →L[K] H K),
    (∀ x i, T x i = (weight i : K) * x i) ∧
    (∀ n x i, F n x i = if i < n then T x i else 0) ∧
    (∀ n, F n ∈ Specs.finiteRank K (H K) (H K)) ∧
    Tendsto F atTop (𝓝 T) ∧ T ∈ Specs.approximable K (H K) (H K) ∧
    ∀ p : ℝ, 1 ≤ p →
      (∀ n : ℕ, 0 < n → (n : ℝ) ^ (1 / p) / Real.sqrt (Real.log ((n : ℝ) + 1)) ≤
        listNorm p (T ∘ units K n)) ∧ ¬ AbsolutelySumming p T
end Spec
end JointAnalysis.AN08.SlowDiagonal
