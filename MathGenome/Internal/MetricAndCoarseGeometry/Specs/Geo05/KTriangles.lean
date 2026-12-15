import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KRound
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KHyperbolic

noncomputable section

open unitInterval
open scoped RealInnerProductSpace ENNReal

namespace Geo05.KTriangles.Spec
universe u v

open KPlanes
open InnerProductGeometry (angle)
open Specs.Geo05.KModels

/-- The distance of the adopted comparison plane, expressed independently of its metric instance. -/
def modelDist (κ : ℝ) : KPlanes.Spec.modelPlane κ → KPlanes.Spec.modelPlane κ → ℝ := by
  unfold KPlanes.Spec.modelPlane
  split
  · exact dist
  · split
    · exact KPlanes.Spec.sphericalDist κ
    · exact KPlanes.Spec.hyperbolicDist κ

/-- The labelled distances on three vertices, allowing coincidence and collinearity. -/
def HasLengths {Y : Type*} [MetricSpace Y] (v : Fin 3 → Y) (a b c : ℝ) : Prop :=
  dist (v 0) (v 1) = a ∧ dist (v 0) (v 2) = b ∧ dist (v 1) (v 2) = c

/-- Existence and congruence for comparison triangles of metric triples. Short
sides are unique, and the isometry carries each normalized side point to the
point with the same arclength measured from the corresponding endpoint. -/

def ComparisonTriangles (κ : ℝ) (Y : Type v) [MetricSpace Y] : Prop :=
  (∀ x y : Y, ENNReal.ofReal (dist x y) < DValue κ →
    ∃ p : SegmentSpec.GeodesicSegment x y, ∀ q : SegmentSpec.GeodesicSegment x y, q = p) ∧
  (∀ {X : Type u} [MetricSpace X] (v : Fin 3 → X),
    ENNReal.ofReal (dist (v 0) (v 1) + dist (v 0) (v 2) + dist (v 1) (v 2)) <
      2 * DValue κ →
    ∃ T : SegmentSpec.GeodesicTriangle Y,
      HasLengths T.v (dist (v 0) (v 1)) (dist (v 0) (v 2)) (dist (v 1) (v 2))) ∧
  (∀ (T T' : SegmentSpec.GeodesicTriangle Y) (a b c : ℝ),
    admissibleLengthsValue κ a b c → HasLengths T.v a b c → HasLengths T'.v a b c →
    ∃ e : Y ≃ᵢ Y, (∀ i, e (T.v i) = T'.v i) ∧
      ∀ (i : Fin 3) (t : I), e ((T.side i).val t) = (T'.side i).val t)

/-- All pairs of side points are covered by orienting two sides from their common
vertex, or orienting a single side from either endpoint. -/
def SideDistances (κ : ℝ) (Y : Type*) [MetricSpace Y] : Prop :=
  (∀ {p x : Y} (g : SegmentSpec.GeodesicSegment p x) (s t : I),
    dist (g.val s) (g.val t) = sameSideDistanceValue (dist p x) s t) ∧
  (∀ {p x y : Y} (g : SegmentSpec.GeodesicSegment p x)
    (h : SegmentSpec.GeodesicSegment p y) (s t : I),
    admissibleLengthsValue κ (dist p x) (dist p y) (dist x y) →
    dist (g.val s) (h.val t) =
      sidePointDistanceValue κ (dist p x) (dist p y) (dist x y) s t)

def comparisonTriangles : Prop :=
  ∀ (κ : ℝ) (m : MetricSpace (KPlanes.Spec.modelPlane κ)),
    m.toDist.dist = modelDist κ →
    @ComparisonTriangles.{u, 0} κ (KPlanes.Spec.modelPlane κ) m

def sideDistances : Prop :=
  ∀ (κ : ℝ) (m : MetricSpace (KPlanes.Spec.modelPlane κ)),
    m.toDist.dist = modelDist κ → @SideDistances κ (KPlanes.Spec.modelPlane κ) m

/-- In each model the positive-leg comparison angle is the ordinary Euclidean
angle in the directions at the apex. Every choice of polar relocation and
coordinates gives that same value. -/
def modelAngles : Prop :=
  (∀ p x y : Flat, angleDefinedValue 0 (dist p x) (dist p y) (dist x y) →
    angle (x - p) (y - p) = comparisonAngleValue 0 (dist p x) (dist p y) (dist x y)) ∧
  (∀ (κ : ℝ), 0 < κ → ∀ (p x y : Spherical κ),
    angleDefinedValue κ (KPlanes.Spec.sphericalDist κ p x)
      (KPlanes.Spec.sphericalDist κ p y) (KPlanes.Spec.sphericalDist κ x y) →
    ∀ (e : Spherical κ ≃ Spherical κ),
      (∀ v w, KPlanes.Spec.sphericalDist κ (e v) (e w) = KPlanes.Spec.sphericalDist κ v w) →
      e p = KPlanes.Spec.sphericalPole κ →
      ∀ (r s : ℝ) (u v : Direction), 0 ≤ r → r < Real.pi → 0 ≤ s → s < Real.pi →
        e x = KPlanes.Spec.sphericalPolar κ r u → e y = KPlanes.Spec.sphericalPolar κ s v →
        angle u.val v.val = comparisonAngleValue κ (KPlanes.Spec.sphericalDist κ p x)
          (KPlanes.Spec.sphericalDist κ p y) (KPlanes.Spec.sphericalDist κ x y)) ∧
  (∀ (κ : ℝ), κ < 0 → ∀ (p x y : Hyperbolic κ),
    angleDefinedValue κ (KPlanes.Spec.hyperbolicDist κ p x)
      (KPlanes.Spec.hyperbolicDist κ p y) (KPlanes.Spec.hyperbolicDist κ x y) →
    ∀ (e : Hyperbolic κ ≃ Hyperbolic κ),
      (∀ v w, KPlanes.Spec.hyperbolicDist κ (e v) (e w) = KPlanes.Spec.hyperbolicDist κ v w) →
      e p = KPlanes.Spec.hyperbolicPole κ →
      ∀ (r s : ℝ) (u v : Direction), 0 ≤ r → 0 ≤ s →
        e x = KPlanes.Spec.hyperbolicPolar κ r u → e y = KPlanes.Spec.hyperbolicPolar κ s v →
        angle u.val v.val = comparisonAngleValue κ (KPlanes.Spec.hyperbolicDist κ p x)
          (KPlanes.Spec.hyperbolicDist κ p y) (KPlanes.Spec.hyperbolicDist κ x y))

end Geo05.KTriangles.Spec
