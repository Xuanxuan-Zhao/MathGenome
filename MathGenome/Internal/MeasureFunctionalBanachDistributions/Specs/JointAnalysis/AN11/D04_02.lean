import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorTests

open TopologicalSpace P102.U4
open Specs.JointAnalysis.AN11.Schwartz

namespace JointAnalysis.AN11.D04_02Spec

universe u

/-- The compact stages consist of all smooth ambient tests supported in K and L. -/
def fixedSupports : Prop :=
  ∀ {d e : ℕ} {X : Opens (Space d)} {Y : Opens (Space e)}
    {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    (B : TestSpace ℂ X →ₗ[ℂ] TestSpace ℂ Y →ₗ[ℂ] E),
    (∀ g, Continuous (fun f => B f g)) → (∀ f, Continuous (B f)) →
    ∀ {K : Compacts (Space d)} {L : Compacts (Space e)}
      (hK : (K : Set (Space d)) ⊆ X) (hL : (L : Set (Space e)) ⊆ Y)
      (q : Seminorm ℂ E), Continuous q →
      ∃ (m n : ℕ) (C : ℝ), 0 < C ∧ ∀ f g,
        q (B (stageInclusion ℂ hK f) (stageInclusion ℂ hL g)) ≤
          C * coordinateSupSeminorm ℂ K m f * coordinateSupSeminorm ℂ L n g

/-- Diagonal Schwartz seminorms bound both derivative order and weight. -/
def schwartz : Prop :=
  ∀ {d e : ℕ} {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    (B : SpaceValue d →ₗ[ℂ] SpaceValue e →ₗ[ℂ] E),
    (∀ g, Continuous (fun f => B f g)) → (∀ f, Continuous (B f)) →
    ∀ q : Seminorm ℂ E, Continuous q →
      ∃ (m n : ℕ) (C : ℝ), 0 < C ∧ ∀ f g,
        q (B f g) ≤ C * pValue m m f * pValue n n g

end JointAnalysis.AN11.D04_02Spec
