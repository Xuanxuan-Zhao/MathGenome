import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BoundedSets
import Mathlib.Analysis.LocallyConvex.StrongTopology

noncomputable section
open Bornology
namespace JointAnalysis.AN07.StrongDualSpec
universe u v

variable (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E]

abbrev Tests := {B : Set E // IsVonNBounded 𝕜 B ∧ B.Nonempty}

abbrev qType := Set E → Seminorm 𝕜 (StrongDual 𝕜 E)
def qValue : qType 𝕜 E := fun B =>
  ⨆ x : B, (normSeminorm 𝕜 𝕜).comp ((topDualPairing 𝕜 E).flip x.val)

def Formula : Prop :=
  ∀ B : Set E, IsVonNBounded 𝕜 B → ∀ f : StrongDual 𝕜 E,
    BddAbove (Set.range fun x : B => ‖f x‖) ∧
    qValue 𝕜 E B f = ⨆ x : B, ‖f x‖

def Empty : Prop := qValue 𝕜 E ∅ = 0

def Generates : Prop :=
  WithSeminorms (fun B : Tests 𝕜 E => qValue 𝕜 E B.val)

abbrev bidualType := Type (max u v)
abbrev bidualValue : bidualType.{u,v} := StrongDual 𝕜 (StrongDual 𝕜 E)



def SeparatedLCS : Prop :=
  T2Space (StrongDual 𝕜 E) ∧ ExpandedFA.P1.LCS 𝕜 (StrongDual 𝕜 E)

def Evaluation : Prop := ∀ x : E, Continuous (fun f : StrongDual 𝕜 E => f x)

abbrev jType := E →ₗ[𝕜] bidualValue 𝕜 E
def jValue [ContinuousSMul 𝕜 E] : jType 𝕜 E where
  toFun x := { (topDualPairing 𝕜 E).flip x with cont := continuous_eval_const x }
  map_add' x y := by ext f; exact map_add f x y
  map_smul' c x := by ext f; exact map_smul f c x

variable [ContinuousSMul 𝕜 E]

def semiValue : Prop := Function.Surjective (jValue 𝕜 E)
def reflexiveValue : Prop :=
  ∃ e : E ≃L[𝕜] bidualValue 𝕜 E, ∀ x, e x = jValue 𝕜 E x


abbrev qSignature := ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E], qType 𝕜 E

abbrev bidualSignature := ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E], Type (max u v)

abbrev jSignature := ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E], jType 𝕜 E

abbrev propertySignature := ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E], Prop

def FormulaStatement : Prop := ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E], Formula 𝕜 E

def EmptyStatement : Prop := ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E], Empty 𝕜 E

def GeneratesStatement : Prop := ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E], Generates 𝕜 E

def SeparatedLCSStatement : Prop := ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E], SeparatedLCS 𝕜 E

def EvaluationStatement : Prop := ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E], Evaluation 𝕜 E

end JointAnalysis.AN07.StrongDualSpec
