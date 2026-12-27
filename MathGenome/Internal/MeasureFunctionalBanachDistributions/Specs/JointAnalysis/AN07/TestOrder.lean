import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests

open TopologicalSpace P102.U4
namespace JointAnalysis.AN07.Expected

/-- The order and bound may both depend on the compact stage. -/
def LocalOrder : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d))
    (u : TestSpace 𝕜 Ω →ₗ[𝕜] 𝕜),
    Continuous u ↔
      ∀ (K : Compacts (Space d)) (hK : (K : Set (Space d)) ⊆ Ω),
        ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : FixedSupport d 𝕜 K,
          ‖u (stageInclusion 𝕜 hK φ)‖ ≤ C * coordinateSupSeminorm 𝕜 K m φ

/-- The complement defining support is relative to the open domain. -/
def LargestVanishing : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)) (u : DistributionSpace 𝕜 Ω),
    relativeSupport u = (Ω : Set (Space d)) \ vanishingRegion u ∧
    IsOpen (vanishingRegion u) ∧ vanishingRegion u ⊆ Ω ∧
    VanishesOn u (vanishingRegion u) ∧
    ∀ U : Set (Space d), IsOpen U → U ⊆ Ω → VanishesOn u U → U ⊆ vanishingRegion u

def SupportLocality : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)) (u : DistributionSpace 𝕜 Ω)
    (φ ψ : TestSpace 𝕜 Ω) (U : Set (Space d)),
    IsOpen U → relativeSupport u ⊆ U → Set.EqOn φ ψ U → u φ = u ψ

end JointAnalysis.AN07.Expected
