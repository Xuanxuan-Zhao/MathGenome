import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BoundedSets
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.GeneralBipolar
import Mathlib.Analysis.LocallyConvex.WithSeminorms

open ExpandedFA.P1

namespace JointAnalysis.AN07.C02_03Spec

def bounded_iff_seminorm_bddAbove : Prop :=
  ∀ (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E]
    {ι : Type*} (p : SeminormFamily 𝕜 E ι) (B : Set E),
    WithSeminorms p → (Bounded B ↔ ∀ i, BddAbove (p i '' B))

def bounded_closure : Prop :=
  ∀ (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E]
    (B : Set E), LCS 𝕜 E → Bounded B → Bounded (closure B)

def bounded_aconv : Prop :=
  ∀ (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E]
    (B : Set E), LCS 𝕜 E → Bounded B → Bounded (GeneralBipolar.aconv 𝕜 B)

def bounded_of_isCompact : Prop :=
  ∀ (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E]
    (B : Set E), LCS 𝕜 E → IsCompact B → Bounded B

end JointAnalysis.AN07.C02_03Spec
