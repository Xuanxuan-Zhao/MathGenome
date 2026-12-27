import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Differences
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Gagliardo
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.FractionalSobolev

noncomputable section
open MeasureTheory P102.Fractional
open scoped ENNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.FourierAN06.Scales.HigherDifference (EuclideanLp)
namespace Specs.JointAnalysis.AN11.BesovGagliardo

def coordinateEnergyType : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    0 < s → s < 1 → p < ∞ → ∀ u : Lp 𝕜 p (volume : Measure (Fin d → ℝ)),
    ExpandedFA.PartIV.FractionalSobolev.differenceEnergy s p u =
      energy (Set.univ : Set (Domain d)) s p (fun x => u x.ofLp)

def equivalenceType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (r : InhomogeneousResolution d) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ → 0 < s → s < 1 →
  (∃ A B : ℝ≥0∞, 0 < A ∧ A < ∞ ∧ 0 < B ∧ B < ∞ ∧
    ∀ f : EuclideanLp d p,
      inhomogeneousBesovNorm r s p p (Tempered.regularLp f) ≤
        A * (‖f‖ₑ + seminorm Set.univ s p f) ∧
      ‖f‖ₑ + seminorm Set.univ s p f ≤
        B * inhomogeneousBesovNorm r s p p (Tempered.regularLp f)) ∧
  (∀ T : Tempered.Distribution d, T ∈ InhomogeneousBesov r s p p ↔
    ∃ f : EuclideanLp d p, Tempered.regularLp f = T ∧ seminorm Set.univ s p f < ∞ ∧
      ∀ g : EuclideanLp d p, Tempered.regularLp g = T → g = f)

end Specs.JointAnalysis.AN11.BesovGagliardo
