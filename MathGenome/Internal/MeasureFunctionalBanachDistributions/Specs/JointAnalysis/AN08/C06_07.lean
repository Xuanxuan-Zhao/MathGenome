import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.LpMAP
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.ContinuousMAP
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_COMPACT
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_CANONICAL
import Mathlib.Analysis.InnerProductSpace.Basic

open ExpandedFA.P1 ExpandedFA.P1.C01SequenceSpaces
open scoped ENNReal
namespace JointAnalysis.AN08.Specs
universe u v

/-- The estimate works on any set covered by the given finite net. -/
def hilbertNet : Prop :=
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (K D : Set H), D.Finite →
    ∀ δ : ℝ, (∀ x ∈ K, ∃ z ∈ D, ‖x - z‖ ≤ δ) →
    ∃ F ∈ finiteRank 𝕜 H H, ‖F‖ ≤ 1 ∧
      Module.finrank 𝕜 F.toLinearMap.range ≤ D.ncard ∧ ∀ x ∈ K, ‖F x - x‖ ≤ δ

def hilbertMAP : Prop :=
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H], HasMetricApproximationProperty 𝕜 H

def schauderBAP : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {e : ℕ → E}
    (h : C15Basis.IsRawSchauderBasis (𝕜 := 𝕜) e),
    ∃ P : ℕ → E →L[𝕜] E, (∀ n x, P n x = Bases.Spec.initialSumValue h n x) ∧
      (∀ n, P n ∈ finiteRank 𝕜 E E ∧ Module.finrank 𝕜 (P n).toLinearMap.range = n ∧
        ‖P n‖ ≤ C15PartialSums.Spec.basisConstant P) ∧
      (∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ K, ‖P n x - x‖ < ε) ∧
      HasLambdaBAP 𝕜 E (C15PartialSums.Spec.basisConstant P)

def sequenceLpMAP : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    HasMetricApproximationProperty 𝕜 (SequenceLp 𝕜 p)

def sequenceC0MAP : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜], HasMetricApproximationProperty 𝕜 (SequenceC0 𝕜)

def functionSpacesMAP : Prop := lpMAP.{u,v} ∧ continuousMap_MAP.{u,v}

end JointAnalysis.AN08.Specs
