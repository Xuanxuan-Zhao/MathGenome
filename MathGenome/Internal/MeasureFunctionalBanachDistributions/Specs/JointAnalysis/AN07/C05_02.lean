import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C05_01
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.TvsUbp
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Basic.ENNReal.Basic

open ExpandedFA.P1 Set
open scoped Topology ENNReal

namespace JointAnalysis.AN07.C05_02Spec
universe u v w z

def NonmeagreOrbits : Prop := TvsUbpSpec.TopologicalBanachSteinhaus.{u,v,w,z}

def BaireOrbits : Prop :=
  ∀ (𝕜 E F ι : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F]
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 E] [ContinuousSMul 𝕜 F] [T2Space E] [T2Space F]
    [BaireSpace E] (A : ι → E →L[𝕜] F),
    (∀ x : E, Bounded (range fun i => A i x)) →
    ∀ V ∈ 𝓝 (0 : F), ∃ U ∈ 𝓝 (0 : E), ∀ i, A i '' U ⊆ V

def FSpaceOrbits : Prop := TvsUbpSpec.FSpaceBanachSteinhaus.{u,v,w,z}

def BoundedImages : Prop :=
  ∀ (𝕜 E F ι : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] (A : ι → E →L[𝕜] F),
    (∀ V ∈ 𝓝 (0 : F), ∃ U ∈ 𝓝 (0 : E), ∀ i, A i '' U ⊆ V) →
    ∀ B : Set E, Bounded B → Bounded (⋃ i, A i '' B)

def NormSupremum : Prop :=
  ∀ (𝕜 E F ι : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [CompleteSpace E] (A : ι → E →L[𝕜] F),
    (∀ x : E, ∃ C : ℝ, ∀ i, ‖A i x‖ ≤ C) → (⨆ i, (‖A i‖₊ : ℝ≥0∞)) < ⊤

def NormSupremumOfNonmeagre : Prop :=
  ∀ (𝕜 E F ι : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [CompleteSpace E]
    [Module ℝ F] [IsScalarTower ℝ 𝕜 F] (A : ι → E →L[𝕜] F),
    ¬ IsMeagre {x : E | Bounded (range fun i => A i x)} →
    (⨆ i, (‖A i‖₊ : ℝ≥0∞)) < ⊤

end JointAnalysis.AN07.C05_02Spec
