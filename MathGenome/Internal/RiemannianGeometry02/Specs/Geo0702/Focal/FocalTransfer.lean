import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.RauchData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Specs.Geo0702.Focal.FocalTransfer

open Set
open SmoothManifolds.AtlasData
open P202.MetricData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.RauchData

universe u

variable {n n' m : ℕ} {M M' N N' : Type u}
  [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
  {S : SmoothManifold n .euclidean M} {S' : SmoothManifold n' .euclidean M'}
  {T : SmoothManifold m .euclidean N} {T' : SmoothManifold m .euclidean N'}
  {f : M → N} {f' : M' → N'} {g : RiemannianMetric S} {g' : RiemannianMetric S'}
  {h : RiemannianMetric T} {h' : RiemannianMetric T'}
  {D : EmbeddedSubmanifold S T f g h} {D' : EmbeddedSubmanifold S' T' f' g' h'}
  {b : ℝ}

def timeInclusion {s : ℝ} (hsb : s ≤ b) (t : Icc (0 : ℝ) s) : Icc (0 : ℝ) b :=
  ⟨t.val, t.property.1, t.property.2.trans hsb⟩

/-- The same normal geodesic up to a positive time in its domain. -/
def initialSegment (c : NormalSegment D b) {s : ℝ} (hs : 0 < s) (hsb : s ≤ b) :
    NormalSegment D s where
  point := c.point
  normal := c.normal
  segment := ⟨hs, fun t => c.segment.phase (timeInclusion hsb t), by
    obtain ⟨I, q, hsub, hq, heq⟩ := c.segment.extends_geodesic
    exact ⟨I, q, fun _ ht => hsub ⟨ht.1, ht.2.trans hsb⟩, hq,
      fun t => heq (timeInclusion hsb t)⟩⟩
  starts := c.starts
  unitSpeed := fun t => c.unitSpeed (timeInclusion hsb t)

abbrev PrefixType := type_of% (@initialSegment.{u})

/-- A matched parallel isometry carries each admissible field on an initial segment to an
admissible field and can only decrease its quadratic index value. -/
def IndexComparison : Prop :=
  ∀ {n n' m : ℕ} {M M' N N' : Type u}
    [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
    {S : SmoothManifold n .euclidean M} {S' : SmoothManifold n' .euclidean M'}
    {T : SmoothManifold m .euclidean N} {T' : SmoothManifold m .euclidean N'}
    {f : M → N} {f' : M' → N'} {g : RiemannianMetric S} {g' : RiemannianMetric S'}
    {h : RiemannianMetric T} {h' : RiemannianMetric T'}
    {D : EmbeddedSubmanifold S T f g h} {D' : EmbeddedSubmanifold S' T' f' g' h'}
    {b : ℝ} (c : NormalSegment D b) (c' : NormalSegment D' b)
    (P : ParallelIsometry c c'), MatchedComparison c c' P →
    ∀ {s : ℝ} (hs : 0 < s) (hsb : s ≤ b),
    let d := initialSegment c hs hsb
    let d' := initialSegment c' hs hsb
    ∀ U : d.admissibleFields, ∃ U' : d'.admissibleFields,
      (∀ t : Icc (0 : ℝ) s, ∃ ht : U.val.val t ∈ c.radialPerpendicular (timeInclusion hsb t),
        U'.val.val t = (P.equiv (timeInclusion hsb t) ⟨U.val.val t, ht⟩).val) ∧
      d'.focalIndexForm U' U' ≤ d.focalIndexForm U U

/-- Focal freedom transfers from the comparison segment to the original segment. -/
def NoFocalTransfer : Prop :=
  ∀ {n n' m : ℕ} {M M' N N' : Type u}
    [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
    {S : SmoothManifold n .euclidean M} {S' : SmoothManifold n' .euclidean M'}
    {T : SmoothManifold m .euclidean N} {T' : SmoothManifold m .euclidean N'}
    {f : M → N} {f' : M' → N'} {g : RiemannianMetric S} {g' : RiemannianMetric S'}
    {h : RiemannianMetric T} {h' : RiemannianMetric T'}
    {D : EmbeddedSubmanifold S T f g h} {D' : EmbeddedSubmanifold S' T' f' g' h'}
    {b : ℝ} (c : NormalSegment D b) (c' : NormalSegment D' b)
    (P : ParallelIsometry c c'), MatchedComparison c c' P →
    (∀ t : Icc (0 : ℝ) b, 0 < t.val → ¬ c'.IsFocalAt t) →
    ∀ t : Icc (0 : ℝ) b, 0 < t.val → ¬ c.IsFocalAt t

end Specs.Geo0702.Focal.FocalTransfer
