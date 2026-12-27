import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Differences
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Gagliardo

noncomputable section
open MeasureTheory P102.Fractional
open scoped ENNReal NNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.FourierAN06.Scales.HigherDifference (EuclideanLp)
namespace Specs.JointAnalysis.AN11.Fractional
universe u

/-- Any Borel set carrying the values a.e. suffices, including either kind of ball. -/
def LocalMap {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜] (μ : Measure X)
    (f : X → 𝕜) (F : 𝕜 → 𝕜) (L : ℝ≥0) : Prop :=
  F 0 = 0 ∧ ∃ S : Set 𝕜, MeasurableSet[borel 𝕜] S ∧ 0 ∈ S ∧
    (∀ᵐ x ∂μ, f x ∈ S) ∧ LipschitzOnWith L F S

def besovEstimatesType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (r : InhomogeneousResolution d) (s : ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)], 0 < s → s < 1 →
  let B := fun f : EuclideanLp d p => inhomogeneousBesovNorm r s p q (Tempered.regularLp f)
  let M := fun f : EuclideanLp d p => eLpNorm f ∞ volume
  ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
    ∀ f : EuclideanLp d p, B f < ∞ → M f < ∞ →
      (∀ g : EuclideanLp d p, B g < ∞ → M g < ∞ →
        ∃ w : EuclideanLp d p, w =ᵐ[volume] (fun x => f x * g x) ∧ B w < ∞ ∧
          B w ≤ C * (M f * B g + M g * B f)) ∧
      (∀ (F : ℂ → ℂ) (L : ℝ≥0), LocalMap volume f F L →
        ∃ w : EuclideanLp d p, w =ᵐ[volume] (fun x => F (f x)) ∧ B w < ∞ ∧
          B w ≤ C * (L * B f))

def sobolevEstimatesType : Prop :=
  ∀ {d : ℕ} {𝕜 : Type u} [RCLike 𝕜] (G : Set (Domain d)) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], IsOpen G → 0 < s → s < 1 → p < ∞ →
  let M := fun f : Space 𝕜 G s p => eLpNorm (firstProjection f) ∞ (domainMeasure G)
  ∀ f : Space 𝕜 G s p, M f < ∞ →
    (∀ g : Space 𝕜 G s p, M g < ∞ →
      ∃ w : Space 𝕜 G s p, firstProjection w =ᵐ[domainMeasure G]
        (fun x => firstProjection f x * firstProjection g x) ∧
        ‖w‖ₑ ≤ M f * ‖g‖ₑ + M g * ‖f‖ₑ) ∧
    (∀ (F : 𝕜 → 𝕜) (L : ℝ≥0), LocalMap (domainMeasure G) (firstProjection f) F L →
      ∃ w : Space 𝕜 G s p, firstProjection w =ᵐ[domainMeasure G]
        (fun x => F (firstProjection f x)) ∧ ‖w‖ₑ ≤ L * ‖f‖ₑ)
end Specs.JointAnalysis.AN11.Fractional
