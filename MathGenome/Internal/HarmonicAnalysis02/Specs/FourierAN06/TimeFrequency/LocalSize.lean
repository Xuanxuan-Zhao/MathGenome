import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.Tiles

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

/-- AN06-C01-09. The size is controlled by the threshold when every tile's time
interval meets the complement of the strict maximal-function level set. -/
def LocalSizeEstimate : Prop :=
  ∀ φ : SchwartzMap ℝ ℂ, AdmissibleProfile φ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Set ℝ) (f : ℝ → ℂ) (τ : ℝ), MeasurableSet E → volume E < ∞ →
        AEStronglyMeasurable f volume →
        (∀ x, ‖f x‖ ≤ E.indicator (fun _ => (1 : ℝ)) x) → 0 < τ →
        ∀ P : Finset Tile,
          (∀ R ∈ P, ∃ x ∈ R.time.carrier,
            intervalMaximal (E.indicator (fun _ => (1 : ℝ))) x ≤ ENNReal.ofReal τ) →
          size P φ f ≤ C * τ

end Specs.FourierAN06.TimeFrequency
