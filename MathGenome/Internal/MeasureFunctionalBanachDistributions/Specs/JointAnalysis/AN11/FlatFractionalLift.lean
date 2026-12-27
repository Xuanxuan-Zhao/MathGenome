import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SliceTrace

noncomputable section
open MeasureTheory P102.Fractional
open scoped ENNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.FourierAN06.Scales.HigherDifference (EuclideanLp)
open Specs.JointAnalysis.AN11.SliceTrace
namespace Specs.JointAnalysis.AN11.FlatFractionalLift

/-- The Gagliardo model of the boundary Besov space (BesovGagliardo.equivalence). -/
abbrev Boundary (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  Space ℂ (Set.univ : Set (Domain n)) (s - 1 / p.toReal) p

def liftType : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    1 < p → p < ∞ → 1 / p.toReal < s → s < 1 → ∀ r : InhomogeneousResolution n,
    ∃ L : Boundary n s p →L[ℂ] Half n s p,
      (∀ g, ∃ v, Extends v (L g) ∧ ∃ f, Slices v f ∧
        (⇑(f 0)) =ᵐ[volume] firstProjection g) ∧
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ T ∈ InhomogeneousBesov r (s - 1 / p.toReal) p p,
        ∃ g, ∃ u : EuclideanLp n p, (⇑u) =ᵐ[volume] firstProjection g ∧
          Tempered.regularLp u = T ∧
          ‖L g‖ₑ ≤ C * inhomogeneousBesovNorm r (s - 1 / p.toReal) p p T

end Specs.JointAnalysis.AN11.FlatFractionalLift
