import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorTests

open TopologicalSpace P102.U4
open Specs.JointAnalysis.AN11.Schwartz
namespace JointAnalysis.AN11.VectorTestingSpec

def testType : Prop :=
  ∀ {d : ℕ} (U : Opens (Space d)) {E : Type*} [AddCommGroup E]
    [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    (T : TestSpace ℂ U →ₗ[ℂ] E),
    (Continuous T ↔ ∀ f : E →L[ℂ] ℂ, Continuous (f ∘ T)) ∧
    (Continuous T ↔ ∀ (K : Compacts (Space d)) (hK : (K : Set (Space d)) ⊆ U)
      (q : Seminorm ℂ E), Continuous q → ∃ (m : ℕ) (C : ℝ), 0 < C ∧
        ∀ φ : FixedSupport d ℂ K, q (T (stageInclusion ℂ hK φ)) ≤ C * coordinateSupSeminorm ℂ K m φ)

def schwartzType : Prop :=
  ∀ (d : ℕ) {E : Type*} [AddCommGroup E]
    [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    (T : SpaceValue d →ₗ[ℂ] E),
    (Continuous T ↔ ∀ f : E →L[ℂ] ℂ, Continuous (f ∘ T)) ∧
    (Continuous T ↔ ∀ q : Seminorm ℂ E, Continuous q → ∃ (m N : ℕ) (C : ℝ),
      0 < C ∧ ∀ φ, q (T φ) ≤ C * pValue m N φ)

end JointAnalysis.AN11.VectorTestingSpec
