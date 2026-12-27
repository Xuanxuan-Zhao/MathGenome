import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS

/-! AN07-D02-03, 05–06. Index zero corresponds to the first step.
The subspaces are the ranges of j n, equipped with the topologies of F n.
No topology on the union is needed to specify the chain. -/

open ExpandedFA.P1 Topology

namespace JointAnalysis.AN07

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
  {F : ℕ → Type w} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
  [∀ n, TopologicalSpace (F n)] (j : ∀ n, F n →ₗ[𝕜] E)

def StepSeminorms := {p : Seminorm 𝕜 E // ∀ n, Continuous (p.comp (j n))}

@[instance_reducible] noncomputable def strictLimitTopology : TopologicalSpace E :=
  (SeminormFamily.moduleFilterBasis (fun p : StepSeminorms j => p.val)).topology

variable [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ 𝕜 (F n)]

structure StrictChain (j : ∀ n, F n →ₗ[𝕜] E) : Prop where
  lcs : ∀ n, LCS 𝕜 (F n)
  hausdorff : ∀ n, T2Space (F n)
  injective : ∀ n, Function.Injective (j n)
  successor : ∀ n, ∃ i : F n →ₗ[𝕜] F (n+1), IsClosedEmbedding i ∧
    (j (n+1)).comp i = j n
  cover : ∀ x : E, ∃ n, x ∈ LinearMap.range (j n)

def IsStrictSystem (j : ∀ n, F n →ₗ[𝕜] E) [TopologicalSpace E] : Prop :=
  StrictChain j ∧ WithSeminorms (fun p : StepSeminorms j => p.val)

namespace StrictSystemSpec

def chainType := ∀ {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
  {F : ℕ → Type w} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
  [∀ n, TopologicalSpace (F n)] [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ 𝕜 (F n)],
  (∀ n, F n →ₗ[𝕜] E) → Prop

def chainValue : chainType := @StrictChain

def topologyType := ∀ {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
  {F : ℕ → Type w} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
  [∀ n, TopologicalSpace (F n)], (∀ n, F n →ₗ[𝕜] E) → TopologicalSpace E

noncomputable def topologyValue : topologyType := @strictLimitTopology

def systemType := ∀ {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
  {F : ℕ → Type w} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
  [∀ n, TopologicalSpace (F n)] [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ 𝕜 (F n)],
  (∀ n, F n →ₗ[𝕜] E) → [TopologicalSpace E] → Prop

def systemValue : systemType := @IsStrictSystem

def Increasing : Prop := ∀ {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
  {F : ℕ → Type w} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
  [∀ n, TopologicalSpace (F n)] [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ 𝕜 (F n)]
  (j : ∀ n, F n →ₗ[𝕜] E), StrictChain j → Monotone (fun n => LinearMap.range (j n))

def Characterization : Prop := ∀ {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
  {F : ℕ → Type w} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
  [∀ n, TopologicalSpace (F n)] [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ 𝕜 (F n)]
  (j : ∀ n, F n →ₗ[𝕜] E) [t : TopologicalSpace E],
  IsStrictSystem j ↔ StrictChain j ∧ t = strictLimitTopology j

end StrictSystemSpec
end JointAnalysis.AN07
