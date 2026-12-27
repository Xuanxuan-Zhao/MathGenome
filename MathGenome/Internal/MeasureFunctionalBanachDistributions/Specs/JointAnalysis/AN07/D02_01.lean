import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

open ExpandedFA.P1

namespace JointAnalysis.AN07.D02_01Spec

section
variable {𝕜 : Type*} [RCLike 𝕜] {I : Type*} [Preorder I] {E : I → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
  (a : ∀ i j, i ≤ j → E j →L[𝕜] E i)

/-- Compatible tuples with the topology induced from the dependent product. -/
def limit : Submodule 𝕜 (∀ i, E i) where
  carrier := {x | ∀ i j (h : i ≤ j), a i j h (x j) = x i}
  zero_mem' := fun i j h => map_zero (a i j h)
  add_mem' := by
    intro x y hx hy i j h
    exact (map_add (a i j h) (x j) (y j)).trans (congrArg₂ (· + ·) (hx i j h) (hy i j h))
  smul_mem' := by
    intro c x hx i j h
    exact (map_smul (a i j h) c (x j)).trans (congrArg (c • ·) (hx i j h))

def projection (i : I) : limit a →L[𝕜] E i :=
  (ContinuousLinearMap.proj i).comp (limit a).subtypeL

end

def ProjectiveLimit : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (I : Type*) [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (E : I → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, Module ℝ (E i)] [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, T2Space (E i)] [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul 𝕜 (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] (a : ∀ i j, i ≤ j → E j →L[𝕜] E i),
    (∀ i, a i i le_rfl = ContinuousLinearMap.id 𝕜 (E i)) →
    (∀ i j k (h : i ≤ j) (h' : j ≤ k), (a i j h).comp (a j k h') = a i k (h.trans h')) →
    IsClosed (limit a : Set (∀ i, E i)) ∧ T2Space (limit a) ∧ LCS 𝕜 (limit a) ∧
    ((∀ i, TranslationComplete (E i)) → TranslationComplete (limit a)) ∧
    ∀ (F : Type*) [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
      [TopologicalSpace F], LCS 𝕜 F → ∀ g : ∀ i, F →L[𝕜] E i,
      (∀ i j (h : i ≤ j), (a i j h).comp (g j) = g i) →
      ∃! f : F →L[𝕜] limit a, ∀ i, (projection a i).comp f = g i

end JointAnalysis.AN07.D02_01Spec
