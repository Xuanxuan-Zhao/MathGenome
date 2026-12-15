import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The pointed ray boundary of GEO-05, D01.04. -/

namespace Geo05.RayClassSpec

universe u

variable {X : Type u} [MetricSpace X] {o : X}

abbrev GeodesicRay := @SegmentSpec.GeodesicRay

def RayAsymptoticType :=
  ∀ {X : Type u} [MetricSpace X] {o : X}, GeodesicRay o → GeodesicRay o → Prop

/-- The ranges of the rays have finite extended Hausdorff distance. -/
def RayAsymptotic (a b : GeodesicRay o) : Prop :=
  Metric.hausdorffEDist (Set.range a.val) (Set.range b.val) < ⊤

def rayAsymptotic_equivalence : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X), Equivalence (@RayAsymptotic X _ o)

def rayAsymptotic_iff_bounded : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (a b : GeodesicRay o),
    RayAsymptotic a b ↔
      ∃ R : ℝ, 0 ≤ R ∧
        (∀ s, ∃ t, dist (a.val s) (b.val t) ≤ R) ∧
        (∀ t, ∃ s, dist (b.val t) (a.val s) ≤ R)

def RayBoundaryType := ∀ {X : Type u} [MetricSpace X], X → Type u

/-- The boundary consists of classes of arclength rays starting at the given point. -/
def RayBoundary (o : X) : Type u :=
  Quot (@RayAsymptotic X _ o)

def rayClassType :=
  ∀ {X : Type u} [MetricSpace X] {o : X}, GeodesicRay o → RayBoundary o

def rayClass (a : GeodesicRay o) : RayBoundary o :=
  Quot.mk _ a

def rayClass_eq_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (a b : GeodesicRay o),
    rayClass a = rayClass b ↔ RayAsymptotic a b

end Geo05.RayClassSpec
