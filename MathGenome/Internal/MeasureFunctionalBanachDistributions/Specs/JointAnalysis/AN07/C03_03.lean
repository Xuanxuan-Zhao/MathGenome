import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS

open ExpandedFA.P1

namespace JointAnalysis.AN07.C03_03Spec

def ProductComplete : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) (E : ι → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, T2Space (E i)] [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul 𝕜 (E i)],
    (∀ i, TranslationComplete (E i)) → TranslationComplete (∀ i, E i)

def ProductFrechet : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) [Countable ι] (E : ι → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)],
    (∀ i, FrechetSpace 𝕜 (E i)) → FrechetSpace 𝕜 (∀ i, E i)

/-- The family of compatibility equations can have arbitrary cardinality
and a different Hausdorff target for each equation. -/
def Compatibility : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) [Countable ι] (E : ι → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)],
    (∀ i, FrechetSpace 𝕜 (E i)) →
    ∀ (J : Type*) (F : J → Type*) [∀ j, AddCommGroup (F j)] [∀ j, Module 𝕜 (F j)]
      [∀ j, TopologicalSpace (F j)] [∀ j, T2Space (F j)]
      (f g : ∀ j, (∀ i, E i) →L[𝕜] F j),
      ∃ S : Submodule 𝕜 (∀ i, E i), (∀ x, x ∈ S ↔ ∀ j, f j x = g j x) ∧
        IsClosed (S : Set (∀ i, E i)) ∧ FrechetSpace 𝕜 S

end JointAnalysis.AN07.C03_03Spec
