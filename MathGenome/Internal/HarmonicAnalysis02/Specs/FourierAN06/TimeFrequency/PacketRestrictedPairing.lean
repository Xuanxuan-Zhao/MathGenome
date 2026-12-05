import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.Tiles
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Rearrangement

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

/-- The major-subset pairing estimate in the proof of AN06-C01-10. The subset
is chosen before the test function, and the constant is uniform in the tiles and selector. -/
def PacketRestrictedPairing : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ), AdmissibleProfile φ →
    ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset Tile) (N : ℝ → ℝ) (E F : Set ℝ) (f : ℝ → ℂ),
        Measurable N → MeasurableSet E → MeasurableSet F →
        0 < volume E → volume E < ∞ → 0 < volume F → volume F < ∞ →
        AEStronglyMeasurable f volume →
        (∀ x, ‖f x‖ ≤ E.indicator (fun _ => (1 : ℝ)) x) →
        ∃ F' ⊆ F, MeasurableSet F' ∧ volume F / 2 ≤ volume F' ∧
          ∀ h : ℝ → ℂ, Measurable h →
            (∀ x, ‖h x‖ ≤ F'.indicator (fun _ => (1 : ℝ)) x) →
            ‖∫ x, packetOutput P N φ f x * star (h x)‖ ≤
              C * (volume E).toReal ^ (1 / r) * (volume F).toReal ^ (1 - 1 / r)

/-- The restricted weak estimate obtained by phase testing. The finite-measure
input set may have measure zero. The weak size uses strict superlevel sets. -/
def PacketRestrictedWeak : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ), AdmissibleProfile φ →
    ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset Tile) (N : ℝ → ℝ) (E : Set ℝ) (f : ℝ → ℂ),
        Measurable N → MeasurableSet E → volume E < ∞ →
        AEStronglyMeasurable f volume →
        (∀ x, ‖f x‖ ≤ E.indicator (fun _ => (1 : ℝ)) x) →
        AN06.Interpolation.RearrangementSpec.weakSizeValue volume r (packetOutput P N φ f) ≤
          ENNReal.ofReal C * volume E ^ (1 / r)

end Specs.FourierAN06.TimeFrequency
