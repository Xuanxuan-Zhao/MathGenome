import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCD

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Specs.Geo05.MBishop

universe u

/-- Synthetic Bishop–Gromov comparison for open balls. -/
def bishopGromovType : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (m : ProbabilityMeasure X), _root_.Geo05.Specs.MCD.cdValue K N m →
    ∀ (x : X) (r R : ℝ), 0 < r → r < R → ENNReal.ofReal R < MDistortion.DValue K N →
      (m.toMeasure (Metric.ball x r)).toReal / (m.toMeasure (Metric.ball x R)).toReal ≥
        MDistortion.VValue K N r / MDistortion.VValue K N R

/-- Synthetic Bishop–Gromov comparison for closed balls at the same strict radii. -/
def bishopGromovClosedBallType : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (m : ProbabilityMeasure X), _root_.Geo05.Specs.MCD.cdValue K N m →
    ∀ (x : X) (r R : ℝ), 0 < r → r < R → ENNReal.ofReal R < MDistortion.DValue K N →
      (m.toMeasure (Metric.closedBall x r)).toReal /
          (m.toMeasure (Metric.closedBall x R)).toReal ≥
        MDistortion.VValue K N r / MDistortion.VValue K N R

end Specs.Geo05.MBishop
