import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLorentz
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

namespace Geo05.KHyperbolic.Spec

open KPlanes

/-- The dimensionless side length in the curvature `-1` normalization. -/
noncomputable def scaledDist (κ : ℝ) (x y : Hyperbolic κ) : ℝ :=
  Real.sqrt (-κ) * KPlanes.Spec.hyperbolicDist κ x y

/-- A metric with the prescribed distance on the adopted hyperboloid carrier. -/
def HasDistance {κ : ℝ} (m : MetricSpace (Hyperbolic κ)) : Prop :=
  m.toDist.dist = KPlanes.Spec.hyperbolicDist κ

def lorentzIsometry : Prop :=
  ∀ {κ : ℝ} (m : MetricSpace (Hyperbolic κ)), HasDistance m →
    ∀ {e : Hyperbolic κ ≃ Hyperbolic κ}, KLorentz.Spec.PreservesLorentz e →
      @Isometry _ _ m.toPseudoMetricSpace.toPseudoEMetricSpace
        m.toPseudoMetricSpace.toPseudoEMetricSpace e

/-- The angle is the Euclidean angle of the unit directions about the relocated apex.
When a leg has length zero the identity holds for every choice of its direction. -/
def cosineLaw : Prop :=
  ∀ {κ : ℝ}, κ < 0 → ∀ {p x y : Hyperbolic κ} {e : Hyperbolic κ ≃ Hyperbolic κ},
    KLorentz.Spec.PreservesLorentz e → e p = KPlanes.Spec.hyperbolicPole κ →
    ∀ {r s : ℝ} {u v : Direction}, 0 ≤ r → 0 ≤ s →
      e x = KPlanes.Spec.hyperbolicPolar κ r u →
      e y = KPlanes.Spec.hyperbolicPolar κ s v →
      Real.cosh (scaledDist κ x y) =
        Real.cosh (scaledDist κ p x) * Real.cosh (scaledDist κ p y) -
        Real.sinh (scaledDist κ p x) * Real.sinh (scaledDist κ p y) *
          Real.cos (InnerProductGeometry.angle u.val v.val)

def triangleInequality : Prop :=
  ∀ {κ : ℝ}, κ < 0 → ∀ p x y : Hyperbolic κ,
    KPlanes.Spec.hyperbolicDist κ x y ≤
      KPlanes.Spec.hyperbolicDist κ p x + KPlanes.Spec.hyperbolicDist κ p y

def radialDistance : Prop :=
  ∀ {κ : ℝ}, κ < 0 → ∀ (r s : ℝ) (u : Direction),
    KPlanes.Spec.hyperbolicDist κ
      (KPlanes.Spec.hyperbolicPolar κ r u) (KPlanes.Spec.hyperbolicPolar κ s u) =
      |r - s| / Real.sqrt (-κ)

/-- Arclength on the unique segment becomes the proportional hyperboloid radius
after moving its initial point to the pole. The radius can be zero. -/
def polarSegment : Prop :=
  ∀ {κ : ℝ}, κ < 0 → ∀ (m : MetricSpace (Hyperbolic κ)), HasDistance m →
    ∀ {x y : Hyperbolic κ} {e : Hyperbolic κ ≃ Hyperbolic κ},
    KLorentz.Spec.PreservesLorentz e → e x = KPlanes.Spec.hyperbolicPole κ →
    ∀ {r : ℝ} {u : Direction}, 0 ≤ r → e y = KPlanes.Spec.hyperbolicPolar κ r u →
      letI := m
      ∃ p : SegmentSpec.UnitSegment x y,
        (∀ t, e (p.val t) = KPlanes.Spec.hyperbolicPolar κ ((t : ℝ) * Real.sqrt (-κ)) u) ∧
        ∀ q : SegmentSpec.UnitSegment x y, q = p

def uniqueSegments : Prop :=
  ∀ {κ : ℝ}, κ < 0 → ∀ (m : MetricSpace (Hyperbolic κ)), HasDistance m →
    letI := m
    ∀ x y : Hyperbolic κ, Nonempty (Unique (SegmentSpec.UnitSegment x y))

end Geo05.KHyperbolic.Spec
