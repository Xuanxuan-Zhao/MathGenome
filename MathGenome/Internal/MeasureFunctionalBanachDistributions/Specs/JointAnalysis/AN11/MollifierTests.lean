import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests

noncomputable section
open P102.U4 TopologicalSpace Filter MeasureTheory
open scoped Topology ContDiff
namespace JointAnalysis.AN11

def scaledKernel {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (ρ : Space d → 𝕜)
    (ε : ℝ) (z : Space d) : 𝕜 := (ε ^ d)⁻¹ • ρ (ε⁻¹ • z)

namespace Expected

def smoothTranslates : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (U : Opens (Space d))
    (ρ : Space d → 𝕜), ContDiff ℝ ∞ ρ → tsupport ρ ⊆ Metric.closedBall 0 1 →
    (∫ z, ρ z) = 1 → ∀ ε : ℝ, 0 < ε → ∀ x : Space d,
    Metric.closedBall x ε ⊆ (U : Set (Space d)) →
    ∃ (V : Opens (Space d)) (K : Compacts (Space d)), x ∈ V ∧
      (K : Set (Space d)) ⊆ U ∧
      ∃ F : List (Fin d) → Space d → FixedSupport d 𝕜 K,
        ∀ l y, y ∈ V →
          (∀ z, F l y z = partialWord (scaledKernel ρ ε) l (y - z)) ∧
          ContinuousAt (F l) y ∧
          ∀ i : Fin d, Tendsto (fun t : ℝ =>
            t⁻¹ • (F l (y + t • coordinateVector d i) - F l y))
            (𝓝[≠] 0) (𝓝 (F (i :: l) y))

def reflectedEstimate : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (ρ : Space d → 𝕜),
    ContDiff ℝ ∞ ρ → tsupport ρ ⊆ Metric.closedBall 0 1 → (∫ z, ρ z) = 1 →
    ∀ K K' : Compacts (Space d), (K : Set (Space d)) ⊆ interior (K' : Set (Space d)) →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ φ : FixedSupport d 𝕜 K,
      ∃ ψ δ : FixedSupport d 𝕜 K',
        (∀ y, ψ y = ∫ z, scaledKernel ρ ε z * φ (y + z)) ∧
        (∀ y, δ y = ψ y - φ y) ∧
        ∀ m, coordinateSupSeminorm 𝕜 K' m δ ≤
          Real.sqrt d * ε * coordinateSupSeminorm 𝕜 K (m+1) φ *
            ∫ z, ‖z‖ * ‖ρ z‖
end Expected
end JointAnalysis.AN11
