import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_01
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.Balls

noncomputable section
open P102.U4 MeasureTheory Metric
open scoped ContDiff ENNReal
namespace JointAnalysis.AN11

def coordMonomial {d : ℕ} (α : MultiIndex d) (y : Space d) : ℝ :=
  (α.map (fun i => y i)).prod

def topPartialSum {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (m : ℕ) (u : Space d → 𝕜)
    (x : Space d) : ℝ :=
  ∑ α : SobolevIndex d m with α.val.card = m, ‖multiPartial u α.val x‖

namespace Expected

def MomentKernel : Prop :=
  ∀ d m : ℕ, ∃ θ : Space d → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    tsupport θ ⊆ ball 0 1 ∧ (∫ y, θ y) = 1 ∧
    ∀ α : MultiIndex d, 0 < α.card → α.card < m →
      (∫ y, θ y * coordMonomial α y) = 0

/-- The smooth estimate uses any essential upper bound B. In particular it
applies with the essential supremum for smooth bounded Sobolev representatives. -/
def DerivativePointwise : Prop :=
  ∀ (d m j : ℕ), 1 ≤ j → j < m →
    ∃ C : ℝ, 0 < C ∧ ∀ {𝕜 : Type} [RCLike 𝕜] (u : Space d → 𝕜),
      ContDiff ℝ ∞ u → ∀ B : ℝ, (∀ᵐ y ∂volume, ‖u y‖ ≤ B) →
      ∀ β : MultiIndex d, β.card = j → ∀ x : Space d, ∀ t : ℝ, 0 < t →
        ‖multiPartial u β x‖ₑ ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (B / t ^ j) + ENNReal.ofReal (t ^ (m - j)) *
            Specs.AN06.Maximal.centeredBallMaximal (topPartialSum m u) x)

end Expected
end JointAnalysis.AN11
