import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C02_02

open ExpandedFA.P1

namespace JointAnalysis.AN07.D02_03Spec

variable {𝕜 I : Type*} [RCLike 𝕜] {X : I → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module 𝕜 (X i)]
  [∀ i, TopologicalSpace (X i)] {E : Type*} [AddCommGroup E] [Module 𝕜 E]

def family (j : ∀ i, X i →ₗ[𝕜] E) :
    SeminormFamily 𝕜 E {p : Seminorm 𝕜 E // ∀ i, Continuous (p.comp (j i))} :=
  fun p => p.val

noncomputable abbrev limitTopology (j : ∀ i, X i →ₗ[𝕜] E) : TopologicalSpace E :=
  (family j).moduleFilterBasis.topology

/-- Algebraic colimit property in vector spaces, independent of all topologies. -/
def AlgebraicLimit [Preorder I] (a : ∀ i k, i ≤ k → X i →ₗ[𝕜] X k)
    (j : ∀ i, X i →ₗ[𝕜] E) : Prop :=
  (∀ i k h, (j k).comp (a i k h) = j i) ∧
  ∀ (V : Type*) [AddCommGroup V] [Module 𝕜 V] (g : ∀ i, X i →ₗ[𝕜] V),
    (∀ i k h, (g k).comp (a i k h) = g i) →
    ∃! T : E →ₗ[𝕜] V, ∀ i, T.comp (j i) = g i

universe w

/-- AN07-D02-03. The topology and continuity test work for arbitrary
structure maps from additive topological groups. Only the last assertion
uses a diagram and its algebraic colimit. -/
def InductiveLimit : Prop :=
  ∀ {𝕜 I : Type*} [RCLike 𝕜] {X : I → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module 𝕜 (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalAddGroup (X i)]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (j : ∀ i, X i →ₗ[𝕜] E),
    letI := limitTopology j
    LCS 𝕜 E ∧ (∀ i, Continuous (j i)) ∧
    (T2Space E ↔ ∀ x : E, x ≠ 0 → ∃ p, family j p x ≠ 0) ∧
    (∀ t : TopologicalSpace E, letI := t
      LCS 𝕜 E → (∀ i, Continuous (j i)) → limitTopology j ≤ t) ∧
    ∀ {F : Type w} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
      [TopologicalSpace F], LCS 𝕜 F →
      (∀ T : E →ₗ[𝕜] F, Continuous T ↔ ∀ i, Continuous (T.comp (j i))) ∧
      (∀ [Preorder I] [IsDirectedOrder I]
        (a : ∀ i k, i ≤ k → X i →ₗ[𝕜] X k), AlgebraicLimit.{_,_,_,_,w} a j →
        ∀ g : ∀ i, X i →ₗ[𝕜] F, (∀ i, Continuous (g i)) →
        (∀ i k h, (g k).comp (a i k h) = g i) →
        ∃! T : E →ₗ[𝕜] F, Continuous T ∧ ∀ i, T.comp (j i) = g i)

end JointAnalysis.AN07.D02_03Spec
