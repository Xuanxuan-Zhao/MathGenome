import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.CompletionQuotient
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_07

open Topology UniformSpace ExpandedFA.P1
namespace JointAnalysis.AN07.D03_08Spec
open TensorTopologySpec CompletionQuotientSpec

section
variable {𝕜 A B : Type*} [RCLike 𝕜]
  [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
  [AddCommGroup B] [Module 𝕜 B] [TopologicalSpace B]

def DenseInCompletion (𝕜 A : Type*) [RCLike 𝕜] [AddCommGroup A] [Module 𝕜 A]
    [TopologicalSpace A] : Prop :=
  ∃ (_ : IsTopologicalAddGroup A) (_ : ContinuousSMul 𝕜 A),
  letI := IsTopologicalAddGroup.rightUniformSpace A
  letI : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 A
  IsEmbedding (Completion.toComplL : A →L[𝕜] Completion A) ∧
    DenseRange (Completion.toComplL : A →L[𝕜] Completion A)

def Extends (f : A →ₗ[𝕜] B) : Prop :=
  ∃ (_ : IsTopologicalAddGroup A) (_ : ContinuousSMul 𝕜 A),
  letI := IsTopologicalAddGroup.rightUniformSpace A
  letI : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 A
  ∃! g : Completion A →L[𝕜] B, ∀ x : A, g x = f x

def CompletedEmbedding (f : A →ₗ[𝕜] B) : Prop :=
  ∃ (_ : IsTopologicalAddGroup A) (_ : ContinuousSMul 𝕜 A)
    (_ : IsTopologicalAddGroup B) (_ : ContinuousSMul 𝕜 B),
  letI := IsTopologicalAddGroup.rightUniformSpace A
  letI := IsTopologicalAddGroup.rightUniformSpace B
  letI : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  letI : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 A
  letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 B
  ∃ g : Completion A →L[𝕜] Completion B,
    (∀ x : A, g x = (f x : Completion B)) ∧ IsEmbedding g ∧
    Set.range g = closure (Set.range fun x : A => (f x : Completion B))

def Compare (Q : A →ₗ[𝕜] B) : Prop :=
  ∃ (_ : IsTopologicalAddGroup A) (_ : ContinuousSMul 𝕜 A)
    (_ : IsTopologicalAddGroup B) (_ : ContinuousSMul 𝕜 B),
  letI := IsTopologicalAddGroup.rightUniformSpace A
  letI : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 A
  ∃ _ : ContinuousSMul 𝕜 (Completion A),
  let i : A →L[𝕜] Completion A := Completion.toComplL
  let K := LinearMap.ker Q
  let L := (K.map i.toLinearMap).topologicalClosure
  ∃ f : (A ⧸ K) →L[𝕜] (Completion A ⧸ L),
    (∀ x, f (K.mkQ x) = L.mkQ (i x)) ∧ IsEmbedding f ∧ DenseRange f ∧ Agreement f ∧
    ∃ g : B →L[𝕜] (Completion A ⧸ L), (∀ x, g (Q x) = L.mkQ (i x)) ∧ Agreement g
end

def density : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F],
    LCS 𝕜 E → LCS 𝕜 F → ∀ tag : Bool,
    DenseInCompletion 𝕜 (Space tag 𝕜 E F)

def extension : Prop :=
  ∀ {𝕜 E F G : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module 𝕜 E] [Module 𝕜 F] [Module 𝕜 G]
    [Module ℝ E] [Module ℝ F] [Module ℝ G]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 G]
    [TopologicalSpace E] [TopologicalSpace F] [UniformSpace G] [IsUniformAddGroup G] [CompleteSpace G]
    [T2Space E] [T2Space F] [T2Space G],
    LCS 𝕜 E → LCS 𝕜 F → LCS 𝕜 G → ∀ b : E →ₗ[𝕜] F →ₗ[𝕜] G,
    Continuous (fun z : E × F => b z.1 z.2) →
    Extends (show Space true 𝕜 E F →ₗ[𝕜] G from TensorProduct.lift b)

def embedding : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F],
    LCS 𝕜 E → LCS 𝕜 F → ∀ (M : Submodule 𝕜 E) (N : Submodule 𝕜 F),
    CompletedEmbedding (show Space false 𝕜 M N →ₗ[𝕜] Space false 𝕜 E F from
      TensorProduct.map M.subtype N.subtype)

def comparison : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F],
    LCS 𝕜 E → LCS 𝕜 F → ∀ (M : Submodule 𝕜 E) (N : Submodule 𝕜 F),
    IsClosed (M : Set E) → IsClosed (N : Set F) →
    Compare (show Space true 𝕜 E F →ₗ[𝕜] Space true 𝕜 (E ⧸ M) (F ⧸ N) from
      TensorProduct.map M.mkQ N.mkQ)

end JointAnalysis.AN07.D03_08Spec
