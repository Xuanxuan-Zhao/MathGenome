import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCD
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MLaws

open MeasureTheory
open scoped ENNReal

namespace Specs.Geo05.MStability

universe u

/-- Compact measured Gromov–Hausdorff stability of the finite-dimensional
curvature-dimension condition below the positive-curvature diameter cutoff. -/
def cd_stable : Prop :=
  ∀ {Xj : ℕ → Type u} {X : Type u}
    [∀ j, MetricSpace (Xj j)] [∀ j, CompactSpace (Xj j)]
    [∀ j, MeasurableSpace (Xj j)] [∀ j, BorelSpace (Xj j)]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (mj : ∀ j, ProbabilityMeasure (Xj j)) (m : ProbabilityMeasure X) (K N : ℝ),
    _root_.Geo05.SegmentSpec.Geodesic X →
    HasFullSupport m →
    1 < N →
    (HasCommonMeasuredRealization mj m ∨ HasMeasuredApproximationMaps mj m) →
    (∀ j, _root_.Geo05.Specs.MCD.cdValue K N (mj j)) →
    (0 < K → ∃ L : ℝ, ENNReal.ofReal L < MDistortion.DValue K N ∧
      ∀ j, Metric.diam (Set.univ : Set (Xj j)) ≤ L) →
    _root_.Geo05.Specs.MCD.cdValue K N m

end Specs.Geo05.MStability
