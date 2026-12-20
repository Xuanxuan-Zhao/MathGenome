import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalTransfer
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.Geo0702.Focal.RauchLength

open Set SmoothManifolds.AtlasData P202.MetricData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.RauchData

universe u

section

variable {n n' m : ℕ} {M M' N N' : Type u}
  [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
  {S : SmoothManifold n .euclidean M} {S' : SmoothManifold n' .euclidean M'}
  {T : SmoothManifold m .euclidean N} {T' : SmoothManifold m .euclidean N'}
  {f : M → N} {f' : M' → N'} {g : RiemannianMetric S} {g' : RiemannianMetric S'}
  {h : RiemannianMetric T} {h' : RiemannianMetric T'}
  {D : EmbeddedSubmanifold S T f g h} {D' : EmbeddedSubmanifold S' T' f' g' h'}

/-- The metric length of a field along the geodesic. -/
def fieldLength {b : ℝ} (c : NormalSegment D b) (J : c.segment.Field)
    (t : Icc (0 : ℝ) b) : ℝ :=
  Real.sqrt (pairing h (c.segment.phase t).1 (J t) (J t))

end

/-- Independent unit bounds on a hypersurface comparison side apply to every
parallel isometry. -/
def IndependentIsMatched : Prop :=
  ∀ {n n' m : ℕ} {M M' N N' : Type u}
  [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
  {S : SmoothManifold n .euclidean M} {S' : SmoothManifold n' .euclidean M'}
  {T : SmoothManifold m .euclidean N} {T' : SmoothManifold m .euclidean N'}
  {f : M → N} {f' : M' → N'} {g : RiemannianMetric S} {g' : RiemannianMetric S'}
  {h : RiemannianMetric T} {h' : RiemannianMetric T'}
  {D : EmbeddedSubmanifold S T f g h} {D' : EmbeddedSubmanifold S' T' f' g' h'}
    {b : ℝ} (c : NormalSegment D b) (c' : NormalSegment D' b),
    n' + 1 = m → IndependentComparison c c' →
    ∀ P : ParallelIsometry c c', MatchedComparison c c' P

/-- Second Rauch length comparison on positive-length segments. -/
def RauchLength : Prop :=
  ∀ {n n' m : ℕ} {M M' N N' : Type u}
  [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
  {S : SmoothManifold n .euclidean M} {S' : SmoothManifold n' .euclidean M'}
  {T : SmoothManifold m .euclidean N} {T' : SmoothManifold m .euclidean N'}
  {f : M → N} {f' : M' → N'} {g : RiemannianMetric S} {g' : RiemannianMetric S'}
  {h : RiemannianMetric T} {h' : RiemannianMetric T'}
  {D : EmbeddedSubmanifold S T f g h} {D' : EmbeddedSubmanifold S' T' f' g' h'}
    {b : ℝ} (c : NormalSegment D b) (c' : NormalSegment D' b),
    n' + 1 = m → IndependentComparison c c' →
    (∀ t : Icc (0 : ℝ) b, 0 < t.val → ¬ c'.IsFocalAt t) →
    ∀ (J : c.segment.Field) (J' : c'.segment.Field),
      c.IsNormalJacobi J → c'.IsNormalJacobi J' →
      fieldLength c J c.segment.left = fieldLength c' J' c'.segment.left →
      ∀ t, fieldLength c' J' t ≤ fieldLength c J t

/-- On a hypersurface a normal Jacobi field of zero initial length vanishes. -/
def ZeroInitialLength : Prop :=
  ∀ {n' m : ℕ} {M' N' : Type u} [TopologicalSpace M'] [TopologicalSpace N']
    {S' : SmoothManifold n' .euclidean M'} {T' : SmoothManifold m .euclidean N'}
    {f' : M' → N'} {g' : RiemannianMetric S'} {h' : RiemannianMetric T'}
    {D' : EmbeddedSubmanifold S' T' f' g' h'}
    {b : ℝ} (c' : NormalSegment D' b), n' + 1 = m →
    ∀ (J' : c'.segment.Field), c'.IsNormalJacobi J' →
      fieldLength c' J' c'.segment.left = 0 → J' = 0

/-- Length comparison on the singleton interval. The fields at time zero
are represented by their restrictions from segments carrying their Jacobi jets. -/
def RauchLengthAtZero : Prop :=
  ∀ {n n' m : ℕ} {M M' N N' : Type u}
  [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
  {S : SmoothManifold n .euclidean M} {S' : SmoothManifold n' .euclidean M'}
  {T : SmoothManifold m .euclidean N} {T' : SmoothManifold m .euclidean N'}
  {f : M → N} {f' : M' → N'} {g : RiemannianMetric S} {g' : RiemannianMetric S'}
  {h : RiemannianMetric T} {h' : RiemannianMetric T'}
  {D : EmbeddedSubmanifold S T f g h} {D' : EmbeddedSubmanifold S' T' f' g' h'}
    {b b' : ℝ} (c : NormalSegment D b) (c' : NormalSegment D' b'),
    n' + 1 = m →
    ∀ (J : c.segment.Field) (J' : c'.segment.Field),
      c.IsNormalJacobi J → c'.IsNormalJacobi J' →
      fieldLength c J c.segment.left = fieldLength c' J' c'.segment.left →
      ∀ t : Icc (0 : ℝ) 0, fieldLength c' J' c'.segment.left ≤ fieldLength c J c.segment.left

end Specs.Geo0702.Focal.RauchLength
