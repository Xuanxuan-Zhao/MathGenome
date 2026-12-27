import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.OptimalFactor
import Mathlib.Analysis.Normed.Lp.lpSpace

open MeasureTheory
open scoped ENNReal
namespace JointAnalysis.AN08.Pietsch.Spec
open Summing.Spec NormingSet.Spec
universe u v w

abbrev BallIndex (𝕜 : Type) (Y : Type v) [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] := {φ : Y →L[𝕜] 𝕜 // ‖φ‖ ≤ 1}

abbrev Target (𝕜 : Type) (Y : Type v) [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] := lp (fun _ : BallIndex 𝕜 Y => 𝕜) ∞

def evaluationIsometry : Prop :=
  ∀ (𝕜 : Type) (Y : Type v) [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y],
    ∃ i : Y →ₗᵢ[𝕜] Target 𝕜 Y, ∀ y φ, i y φ = φ.val y

def lowerBound : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] [SecondCountableTopology 𝕜]
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : X →L[𝕜] Y) (i : Y →ₗᵢ[𝕜] Target 𝕜 Y)
    {p : ℝ} (hp : 1 ≤ p) (K : Type w) [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.Regular],
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    ∀ (V : X →L[𝕜] C(K, 𝕜)) (U : Lp 𝕜 (ENNReal.ofReal p) μ →L[𝕜] Target 𝕜 Y),
    (∀ x, U (ContinuousMap.toLp (ENNReal.ofReal p) μ 𝕜 (V x)) = i (T x)) →
    AbsolutelySumming p T ∧ piNorm p T ≤ ‖U‖ * ‖V‖

def closureFactor : Prop := optimalFactorType.{u,v}

def measureExists : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (K : Set (WeakDual 𝕜 X)) [MeasurableSpace K] [BorelSpace K]
    (T : X →L[𝕜] Y) {p : ℝ}, normingValue K → 1 ≤ p → AbsolutelySumming p T →
    ∃ μ : Measure K, dominationValue K T p (piNorm p T) μ

def attained : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] [SecondCountableTopology 𝕜]
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (K : Set (WeakDual 𝕜 X)) [MeasurableSpace K] [BorelSpace K]
    (T : X →L[𝕜] Y) {p : ℝ} (μ : Measure K) (i : Y →ₗᵢ[𝕜] Target 𝕜 Y),
    (∀ y φ, i y φ = φ.val y) → AbsolutelySumming p T →
    ∀ h : dominationValue K T p (piNorm p T) μ,
    letI : CompactSpace K := isCompact_iff_compactSpace.mp h.1.2.1
    letI : IsProbabilityMeasure μ := h.2.2.2.1
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal h.2.1⟩
    ∃ (V : X →L[𝕜] C(K, 𝕜)) (U : Lp 𝕜 (ENNReal.ofReal p) μ →L[𝕜] Target 𝕜 Y),
      (∀ x, V x = evaluationValue K x) ∧
      (∀ x, U (ContinuousMap.toLp (ENNReal.ofReal p) μ 𝕜 (V x)) = i (T x)) ∧
      ‖U‖ * ‖V‖ = piNorm p T

def hilbertFactor : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] [SecondCountableTopology 𝕜]
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (K : Set (WeakDual 𝕜 X)) [MeasurableSpace K] [BorelSpace K]
    (T : X →L[𝕜] Y) (μ : Measure K), AbsolutelySumming 2 T →
    ∀ h : dominationValue K T 2 (piNorm 2 T) μ,
    letI : CompactSpace K := isCompact_iff_compactSpace.mp h.1.2.1
    letI : IsProbabilityMeasure μ := h.2.2.2.1
    ∃ U : Lp 𝕜 2 μ →L[𝕜] Y, ‖U‖ = piNorm 2 T ∧
      ∀ x, U (ContinuousMap.toLp 2 μ 𝕜 (evaluationValue K x)) = T x

end JointAnalysis.AN08.Pietsch.Spec
