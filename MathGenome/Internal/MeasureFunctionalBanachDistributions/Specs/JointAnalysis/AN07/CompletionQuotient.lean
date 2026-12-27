import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.LCSCompletion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C02_04

open UniformSpace Topology
namespace JointAnalysis.AN07.CompletionQuotientSpec

/-- Both quotient spaces carry their translation uniformities. -/
def Agreement {𝕜 A B : Type*} [RCLike 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousSMul 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [ContinuousSMul 𝕜 B] (f : A →L[𝕜] B) : Prop :=
  letI := IsTopologicalAddGroup.rightUniformSpace A
  letI := IsTopologicalAddGroup.rightUniformSpace B
  letI : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  letI : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 A
  letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 B
  (∃ e : Completion A ≃L[𝕜] Completion B, ∀ x : A, e x = (f x : Completion B)) ∧
  (CompleteSpace B → ∃ e : Completion A ≃L[𝕜] B, ∀ x : A, e x = f x)

/-- AN07-D03-08, general quotient comparison. Local convexity is unnecessary. -/
def Comparison : Prop :=
  ∀ (𝕜 T : Type*) [RCLike 𝕜] [AddCommGroup T] [Module 𝕜 T]
    [UniformSpace T] [IsUniformAddGroup T] [T2Space T] [ContinuousSMul 𝕜 T]
    (K : Submodule 𝕜 T), IsClosed (K : Set T) →
    letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 T
    ∃ _ : ContinuousSMul 𝕜 (Completion T),
    let i : T →L[𝕜] Completion T := Completion.toComplL
    let L := (K.map i.toLinearMap).topologicalClosure
    ∃ f : (T ⧸ K) →L[𝕜] (Completion T ⧸ L),
      (∀ x, f (K.mkQ x) = L.mkQ (i x)) ∧ IsEmbedding f ∧ DenseRange f ∧ Agreement f

end JointAnalysis.AN07.CompletionQuotientSpec
