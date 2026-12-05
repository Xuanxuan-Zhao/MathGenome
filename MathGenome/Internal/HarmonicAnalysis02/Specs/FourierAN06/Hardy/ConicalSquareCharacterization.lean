import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.ConicalSquareForward
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.ConicalSynthesis

/-! AN06-C06-09, conical square functions on real Hardy spaces. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Specs.FourierAN06.Hardy.ConicalSquareCharacterization

open RealHardyDefinitions ConicalSquareDefinition ConicalSquareForward ConicalSynthesis
open FourierAN06.Testing.Reproducing
  (IsRadialBump laplacianPower rayMass IsReproducingPair)

/-- Every prescribed radial bump and sufficiently high Laplacian power gives a
reproducing pair and both Hardy estimates. The constants are uniform in the
tempered distribution. -/
def HardyConicalSquareEquivalence : Prop :=
  ∀ {d N : ℕ} {p : ℝ}, Admissible d p N →
    ∀ (k : ℕ), cancellationOrder d p < 2 * k →
      ∀ b : Schwartz d, IsRadialBump b →
        ∃ (c : ℝ) (Φ : Schwartz d), 0 < c ∧
          (∀ ξ : Euclidean d, ξ ≠ 0 →
            c = (Real.sqrt (rayMass (laplacianPower k b) ξ))⁻¹) ∧
          let ψ : Schwartz d := c • laplacianPower k b
          IsReproducingPair ψ Φ ∧
          HasVanishingMoments (cancellationOrder d p) ψ ∧
          (∀ f : Tempered d, Measurable (squareFunction ψ f)) ∧
          ∃ C C' : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ 0 < C' ∧ C' < ⊤ ∧
            (∀ f : Tempered d, IsHardy p N f →
              LowFrequencyVanishes Φ f ∧ squareENorm p ψ f ≤ C * hardyENorm p N f) ∧
            (∀ f : Tempered d, squareENorm p ψ f < ⊤ → LowFrequencyVanishes Φ f →
              IsHardy p N f ∧ hardyENorm p N f ≤ C' * squareENorm p ψ f)

end Specs.FourierAN06.Hardy.ConicalSquareCharacterization
