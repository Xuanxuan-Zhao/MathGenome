import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CompactGeodesicLimit
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KCompactData
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLowerStability
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KPointedData
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KUpperStability

set_option autoImplicit false

namespace Geo05

universe u v

/-- A common CBB bound passes to a proper geodesic pointed limit. -/
theorem cbb_of_pointedApproxConverges
    {XSeq : ℕ → Type u} {X : Type v} [∀ i, MetricSpace (XSeq i)] [MetricSpace X]
    [∀ i, ProperSpace (XSeq i)] [ProperSpace X] {o : ∀ i, XSeq i} {p : X} {k : ℝ}
    (_hgeo : ∀ i, Geodesic (XSeq i)) (_hgeoLimit : Geodesic X)
    (hconv : PointedApproxConverges XSeq X o p)
    (hbound : ∀ i, CBB k (XSeq i)) : CBB k X :=
  cbb_of_finiteDistanceApproximation k XSeq X hconv.finiteDistanceApproximation hbound

/-- A common CAT bound passes to a proper geodesic pointed limit. -/
theorem cat_of_pointedApproxConverges
    {XSeq : ℕ → Type u} {X : Type v} [∀ i, MetricSpace (XSeq i)] [MetricSpace X]
    [∀ i, ProperSpace (XSeq i)] [ProperSpace X] {o : ∀ i, XSeq i} {p : X} {k : ℝ}
    (_hgeo : ∀ i, Geodesic (XSeq i)) (hgeoLimit : Geodesic X)
    (hconv : PointedApproxConverges XSeq X o p)
    (hbound : ∀ i, CAT k (XSeq i)) : CAT k X :=
  KUpperStability.cat_of_finiteDistanceApproximation hgeoLimit
    hconv.finiteDistanceApproximation hbound

/-- A common CBB bound passes to a compact Gromov–Hausdorff limit. -/
theorem cbb_of_compactGHConverges
    {XSeq : ℕ → Type u} {X : Type v} [∀ i, MetricSpace (XSeq i)] [MetricSpace X]
    [∀ i, CompactSpace (XSeq i)] [CompactSpace X] [∀ i, Nonempty (XSeq i)] [Nonempty X]
    {k : ℝ} (_hgeo : ∀ i, Geodesic (XSeq i)) (hconv : CompactGHConverges XSeq X)
    (hbound : ∀ i, CBB k (XSeq i)) : CBB k X :=
  cbb_of_finiteDistanceApproximation k XSeq X
    (finiteDistanceApproximation_of_compactGH XSeq X hconv) hbound

/-- A common CAT bound passes to a compact Gromov–Hausdorff limit. -/
theorem cat_of_compactGHConverges
    {XSeq : ℕ → Type u} {X : Type v} [∀ i, MetricSpace (XSeq i)] [MetricSpace X]
    [∀ i, CompactSpace (XSeq i)] [CompactSpace X] [∀ i, Nonempty (XSeq i)] [Nonempty X]
    {k : ℝ} (hgeo : ∀ i, Geodesic (XSeq i)) (hconv : CompactGHConverges XSeq X)
    (hbound : ∀ i, CAT k (XSeq i)) : CAT k X :=
  KUpperStability.cat_of_finiteDistanceApproximation
    (geodesicOfCompactGHConverges hgeo hconv)
    (finiteDistanceApproximation_of_compactGH XSeq X hconv) hbound

end Geo05
