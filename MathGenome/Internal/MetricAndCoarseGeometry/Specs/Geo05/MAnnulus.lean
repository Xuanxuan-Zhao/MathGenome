import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCD
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

open MeasureTheory Set unitInterval
open scoped ENNReal

namespace Specs.Geo05.MAnnulus

universe u

/-- The closed annulus estimate for the radial pushforward of the reference probability. -/
def radial_annulus : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (m : ProbabilityMeasure X), _root_.Geo05.Specs.MCD.cdValue K N m →
    ∀ (x : X) (a b : ℝ), 0 < a → a ≤ b → ENNReal.ofReal b < MDistortion.DValue K N →
    ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 →
    let ν := Measure.map (dist x) m.toMeasure
    (⨅ r : Icc a b, MDistortion.tauValue K N (t : ℝ) r ^ N) * ν (Icc a b) ≤
      ν (Icc ((t : ℝ) * a) ((t : ℝ) * b))

end Specs.Geo05.MAnnulus
