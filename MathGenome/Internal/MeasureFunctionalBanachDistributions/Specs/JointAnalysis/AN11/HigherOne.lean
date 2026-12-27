import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_02

open TopologicalSpace MeasureTheory Filter P102.U4
open scoped Topology ContDiff
namespace JointAnalysis.AN11.Expected

def MixedBound : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (f : Space d → 𝕜),
    ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → ∀ x,
    ‖f x‖ ≤ ∫ y, ‖multiPartial f (Finset.univ : Finset (Fin d)).val y‖

def HigherOne : Prop :=
  ∀ {d m : ℕ} {𝕜 : Type} [RCLike 𝕜], d ≤ m →
    ∀ u : Sobolev 𝕜 (⊤ : Opens (Space d)) m 1,
    ∃ f : Space d → 𝕜, ContDiff ℝ (m - d : ℕ) f ∧ RepresentsSobolevAtLowOrders u f
where
  RepresentsSobolevAtLowOrders {d m : ℕ} {𝕜 : Type} [RCLike 𝕜]
      (u : Sobolev 𝕜 (⊤ : Opens (Space d)) m 1) (f : Space d → 𝕜) : Prop :=
    ∀ α : SobolevIndex d m, α.val.card ≤ m - d →
      (sobolevDerivative u α : Space d → 𝕜) =ᵐ[volume] multiPartial f α.val ∧
      Continuous (multiPartial f α.val) ∧
      Tendsto (multiPartial f α.val) (cocompact _) (𝓝 0) ∧
      (∀ x, ‖multiPartial f α.val x‖ ≤ ‖u‖) ∧
      (α.val.card < m - d → ∀ x y,
        ‖multiPartial f α.val x - multiPartial f α.val y‖ ≤
          d * ‖u‖ * ‖x - y‖)

end JointAnalysis.AN11.Expected
