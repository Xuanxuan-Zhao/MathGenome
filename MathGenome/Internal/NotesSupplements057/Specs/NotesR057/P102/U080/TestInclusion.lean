import MathGenome.Internal.FourierSobolev.P102.U4.NegativeSobolev

noncomputable section
open TopologicalSpace MeasureTheory P102.U4
open scoped ENNReal Distributions
namespace NotesR057.P102.U080

/-- R057-P1-02-080. Canonical endpoint inclusions with the compact-step constants. -/
def TestInclusionStatement : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d))
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p = 1 ∨ p = ∞ →
    ∃ J : TestSpace 𝕜 Ω →L[𝕜] SobolevZero 𝕜 Ω 1 p,
      Function.Injective J ∧
      (∀ φ, J φ = testSobolevZero Ω p φ) ∧
      (∀ φ, sobolevUnderlying (J φ).val = testToDomainLp Ω p φ) ∧
      (∀ φ (α : SobolevIndex d 1), sobolevDerivative (J φ).val α =
        testToDomainLp Ω p (testPartialWord Ω (α.val.sort (· ≤ ·)) φ)) ∧
      ∀ (K : Compacts (Space d)) (hK : (K : Set (Space d)) ⊆ Ω),
        Continuous (J ∘ stageInclusion 𝕜 hK) ∧
        ∀ φ : FixedSupport d 𝕜 K, ‖J (stageInclusion 𝕜 hK φ)‖ ≤
          (d + 1 : ℝ) * (if p = 1 then volume.real (K : Set (Space d)) else 1) *
            coordinateSupSeminorm 𝕜 K 1 φ

end NotesR057.P102.U080
