import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.GH
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Pointed
import Mathlib.Topology.MetricSpace.ProperSpace

set_option autoImplicit false

namespace Specs.Geo05.KStability


universe u v

/-- A common lower curvature bound is preserved by pointed convergence of
proper geodesic spaces to a proper geodesic space. -/
def cbbOfPointedApproxConvergesType : Prop :=
  ∀ {XSeq : ℕ → Type u} {X : Type v} [∀ i, MetricSpace (XSeq i)] [MetricSpace X]
    [∀ i, ProperSpace (XSeq i)] [ProperSpace X]
    {o : ∀ i, XSeq i} {p : X} {k : ℝ},
    (∀ i, _root_.Geo05.SegmentSpec.Geodesic (XSeq i)) → _root_.Geo05.SegmentSpec.Geodesic X →
    PointedApproxConverges XSeq X o p →
    (∀ i, _root_.Geo05.ComparisonSpec.cbb k (XSeq i)) → _root_.Geo05.ComparisonSpec.cbb k X

/-- A common upper curvature bound is preserved by pointed convergence of
proper geodesic spaces to a proper geodesic space. -/
def catOfPointedApproxConvergesType : Prop :=
  ∀ {XSeq : ℕ → Type u} {X : Type v} [∀ i, MetricSpace (XSeq i)] [MetricSpace X]
    [∀ i, ProperSpace (XSeq i)] [ProperSpace X]
    {o : ∀ i, XSeq i} {p : X} {k : ℝ},
    (∀ i, _root_.Geo05.SegmentSpec.Geodesic (XSeq i)) → _root_.Geo05.SegmentSpec.Geodesic X →
    PointedApproxConverges XSeq X o p →
    (∀ i, _root_.Geo05.ComparisonSpec.cat k (XSeq i)) → _root_.Geo05.ComparisonSpec.cat k X

/-- A common lower curvature bound is preserved by compact Gromov–Hausdorff
convergence of nonempty compact geodesic spaces. -/
def cbbOfCompactGHConvergesType : Prop :=
  ∀ {XSeq : ℕ → Type u} {X : Type v} [∀ i, MetricSpace (XSeq i)] [MetricSpace X]
    [∀ i, CompactSpace (XSeq i)] [CompactSpace X] [∀ i, Nonempty (XSeq i)] [Nonempty X]
    {k : ℝ},
    (∀ i, _root_.Geo05.SegmentSpec.Geodesic (XSeq i)) → CompactGHConverges XSeq X →
    (∀ i, _root_.Geo05.ComparisonSpec.cbb k (XSeq i)) → _root_.Geo05.ComparisonSpec.cbb k X

/-- A common upper curvature bound is preserved by compact Gromov–Hausdorff
convergence of nonempty compact geodesic spaces. -/
def catOfCompactGHConvergesType : Prop :=
  ∀ {XSeq : ℕ → Type u} {X : Type v} [∀ i, MetricSpace (XSeq i)] [MetricSpace X]
    [∀ i, CompactSpace (XSeq i)] [CompactSpace X] [∀ i, Nonempty (XSeq i)] [Nonempty X]
    {k : ℝ},
    (∀ i, _root_.Geo05.SegmentSpec.Geodesic (XSeq i)) → CompactGHConverges XSeq X →
    (∀ i, _root_.Geo05.ComparisonSpec.cat k (XSeq i)) → _root_.Geo05.ComparisonSpec.cat k X

end Specs.Geo05.KStability
