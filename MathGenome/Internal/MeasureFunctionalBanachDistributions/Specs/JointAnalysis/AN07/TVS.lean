import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.TvsDefinitions
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! AN-07, chapters 2–3. Use ExpandedFA.P1.TVS and LCS with a separate
T2Space assumption in separated contexts. Positive dilations and convexity
use the compatible real action. Nets have nonempty directed preorder domains. -/

open ExpandedFA.P1 TopologicalSpace
open scoped Pointwise

namespace JointAnalysis.AN07

def AbsolutelyConvex (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] (A : Set E) : Prop :=
  Balanced 𝕜 A ∧ Convex ℝ A

namespace TVSSpec

def absoluteType := ∀ (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E], Set E → Prop

def absoluteValue : absoluteType := fun 𝕜 {_} _ _ _ _ _ A =>
  (∀ a : 𝕜, ‖a‖ ≤ 1 → a • A ⊆ A) ∧ Convex ℝ A

def gaugeType := ∀ {E : Type*} [AddCommGroup E] [Module ℝ E], Set E → E → ℝ

noncomputable def gaugeValue : gaugeType := fun {_} _ _ A x =>
  sInf {t : ℝ | 0 < t ∧ x ∈ t • A}

universe u v w

def seminormType := ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E]
  [Module 𝕜 E], Type v

def seminormValue : seminormType := fun 𝕜 E _ _ _ => Seminorm 𝕜 E

def definingType := ∀ {𝕜 : Type u} {E : Type v} {ι : Type w} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E], (ι → Seminorm 𝕜 E) → Prop

def definingValue : definingType := fun {_ _ _} _ _ _ _ p => WithSeminorms p

def LinearContinuity : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F],
    TVS 𝕜 E → TVS 𝕜 F → ∀ f : E →ₗ[𝕜] F, ContinuousAt f 0 → Continuous f

def InvariantMetric : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [T2Space E] [MetrizableSpace E] (h : TVS 𝕜 E),
    letI := h.1
    ∃ m : MetricSpace E, m.toUniformSpace = IsTopologicalAddGroup.rightUniformSpace E ∧
      (letI := m
       ∀ x y z : E, dist (x + z) (y + z) = dist x y)

def tvsType := TvsDefinitionsSpec.tvsType.{u, v}
def tvsValue := TvsDefinitionsSpec.tvsValue.{u, v}

def lcsType := TvsDefinitionsSpec.lcsType.{u, v}
def lcsValue := TvsDefinitionsSpec.lcsValue.{u, v}

def balancedType := TvsDefinitionsSpec.balancedType.{u, v}
def balancedValue := TvsDefinitionsSpec.balancedValue.{u, v}

def absorbingType := TvsDefinitionsSpec.absorbingType.{u}
def absorbingValue := TvsDefinitionsSpec.absorbingValue.{u}

def boundedType := TvsDefinitionsSpec.boundedType.{u}
def boundedValue := TvsDefinitionsSpec.boundedValue.{u}

def cauchyNetType := TvsDefinitionsSpec.cauchyNetType.{u, v}
def cauchyNetValue := TvsDefinitionsSpec.cauchyNetValue.{u, v}

def completeType := TvsDefinitionsSpec.completeType.{u}
def completeValue := TvsDefinitionsSpec.completeValue.{u}

def fSpaceType := TvsDefinitionsSpec.fSpaceType.{u, v}
def fSpaceValue := TvsDefinitionsSpec.fSpaceValue.{u, v}

def frechetSpaceType := TvsDefinitionsSpec.frechetSpaceType.{u, v}
def frechetSpaceValue := TvsDefinitionsSpec.frechetSpaceValue.{u, v}

def JointContinuity : Prop := TvsDefinitionsSpec.JointContinuity.{u, v}
def LocalConvexity : Prop := TvsDefinitionsSpec.LocalConvexity.{u, v}
def TranslationUniformity : Prop := TvsDefinitionsSpec.TranslationUniformity.{u}
def CauchyNets : Prop := TvsDefinitionsSpec.CauchyNets.{u, v}
def CompleteNets : Prop := TvsDefinitionsSpec.CompleteNets.{u, v}
def CompleteNetsIff : Prop := TvsDefinitionsSpec.CompleteNetsIff.{u}

end TVSSpec
end JointAnalysis.AN07
