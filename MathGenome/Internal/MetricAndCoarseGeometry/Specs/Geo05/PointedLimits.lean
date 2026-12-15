import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Pointed
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Intrinsic
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Stability of length and geodesicity under pointed convergence (C02.03). -/

open scoped NNReal

namespace Specs.Geo05.PointedLimits

universe u v

/-- A local approximation transfers a source midpoint with controlled error. -/
def ApproximateMidpointOfPointedApproximation : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {o : X} {p : Y} {R : ℝ} {δ : ℝ≥0}
    {f : Metric.closedBall o R → Y},
    Intrinsic.lengthSpaceValue X → IsPointedApproximation o p R δ f →
    ∀ (x y : Y) (r : ℝ), dist x p ≤ r → dist y p ≤ r → 3 * r + 3 < R →
      (δ : ℝ) < 1 / 4 →
      ∃ a b m : Metric.closedBall o R,
        dist (f a) x ≤ (δ : ℝ) ∧ dist (f b) y ≤ (δ : ℝ) ∧
        dist (a : X) o ≤ r + 2 * (δ : ℝ) ∧
        dist (b : X) o ≤ r + 2 * (δ : ℝ) ∧
        dist a b ≤ dist x y + 3 * (δ : ℝ) ∧
        dist (m : X) o < R ∧ Intrinsic.isMidpointValue a b m (δ : ℝ) ∧
        Intrinsic.isMidpointValue x y (f m) (9 * (δ : ℝ) / 2)

/-- A complete pointed limit of length spaces is a length space. -/
def LengthSpaceOfPointedApproxConverges : Prop :=
  ∀ {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    {o : ∀ i, X i} {p : Y} [CompleteSpace Y],
    (∀ i, Intrinsic.lengthSpaceValue (X i)) → PointedApproxConverges X Y o p →
      Intrinsic.lengthSpaceValue Y

/-- A proper pointed limit of length spaces is geodesic. -/
def GeodesicOfProperPointedLimitOfLengthSpaces : Prop :=
  ∀ {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    {o : ∀ i, X i} {p : Y} [ProperSpace Y],
    (∀ i, Intrinsic.lengthSpaceValue (X i)) → PointedApproxConverges X Y o p →
      _root_.Geo05.SegmentSpec.Geodesic Y

/-- A proper pointed limit of proper geodesic spaces is geodesic. -/
def GeodesicOfProperPointedLimitOfProperGeodesicSpaces : Prop :=
  ∀ {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    {o : ∀ i, X i} {p : Y} [∀ i, ProperSpace (X i)] [ProperSpace Y],
    (∀ i, _root_.Geo05.SegmentSpec.Geodesic (X i)) → PointedApproxConverges X Y o p →
      _root_.Geo05.SegmentSpec.Geodesic Y

end Specs.Geo05.PointedLimits
