import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KPlanes
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KModels
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

noncomputable section

open unitInterval
open scoped RealInnerProductSpace

namespace Geo05.KRound.Spec

open KPlanes (Ambient Direction Flat Spherical)
open KPlanes.Spec (sphericalDist sphericalPole sphericalPolar)
open InnerProductGeometry (angle)

/-- The round distance at curvature κ is a metric when κ is positive. -/
abbrev metric : Prop := KPlanes.Spec.sphericalMetric

/-- Orthogonal maps act by surjective isometries on the round model. -/
def orthogonalAction : Prop :=
  ∀ (κ : ℝ) (A : Ambient ≃ₗᵢ[ℝ] Ambient), ∃ e : Spherical κ ≃ Spherical κ,
    (∀ x, (e x).point = A x.point) ∧
      ∀ x y, sphericalDist κ (e x) (e y) = sphericalDist κ x y

def moveToPole : Prop :=
  ∀ (κ : ℝ) (x : Spherical κ), ∃ A : Ambient ≃ₗᵢ[ℝ] Ambient,
    A x.point = (sphericalPole κ).point

def transverseAction : Prop :=
  ∀ B : Flat ≃ₗᵢ[ℝ] Flat, ∃ A : Ambient ≃ₗᵢ[ℝ] Ambient,
    ∀ (a : ℝ) (v : Flat), A (WithLp.toLp 2 (a, v)) = WithLp.toLp 2 (a, B v)

/-- The angular radius in these coordinates is √κ times the model distance. -/
def polarNormalForm : Prop :=
  ∀ (κ : ℝ), 0 < κ → ∀ x : Spherical κ,
    let r := Real.sqrt κ * sphericalDist κ (sphericalPole κ) x
    x.point ≠ -(sphericalPole κ).point ↔
      0 ≤ r ∧ r < Real.pi ∧ ∃ u : Direction, x = sphericalPolar κ r u

def polarDirectionUnique : Prop :=
  ∀ (κ r : ℝ), 0 < r → r < Real.pi → Function.Injective (sphericalPolar κ r)

/-- The radial arc is the unique normalized metric segment to the stated endpoint.
The parameter is proportional to arclength, including at radius zero. -/
def radialGeodesic : Prop :=
  ∀ (κ : ℝ), 0 < κ → ∀ (m : MetricSpace (Spherical κ)),
    m.toDist.dist = sphericalDist κ →
    ∀ (r : ℝ) (u : Direction), 0 ≤ r → r < Real.pi →
      ∃ p : @SegmentSpec.GeodesicSegment (Spherical κ) m
          (sphericalPole κ) (sphericalPolar κ r u),
        (∀ t : I, p.val t = sphericalPolar κ ((t : ℝ) * r) u) ∧
        ∀ q : @SegmentSpec.GeodesicSegment (Spherical κ) m
            (sphericalPole κ) (sphericalPolar κ r u), q = p

/-- The cosine law uses the ordinary angle between the transverse unit directions. -/
def cosineLaw : Prop :=
  ∀ (κ : ℝ), 0 < κ → ∀ (r s : ℝ) (u v : Direction),
    sphericalDist κ (sphericalPolar κ r u) (sphericalPolar κ s v) =
      Specs.Geo05.KModels.oppositeLengthValue κ (r / Real.sqrt κ) (s / Real.sqrt κ)
        (angle u.val v.val)

def directionAngleTriangle : Prop :=
  ∀ u v w : Direction, angle u.val w.val ≤ angle u.val v.val + angle v.val w.val

end Geo05.KRound.Spec
