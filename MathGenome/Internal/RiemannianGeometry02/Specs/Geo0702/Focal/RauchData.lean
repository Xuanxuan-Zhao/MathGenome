import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.Geo0702.Focal.RauchData

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.CurveConnectionData
open Specs.Geo0702.Focal.FocalData
open Set

universe u

variable {n n' m : ℕ} {M M' N N' : Type u}
  [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
  {S : SmoothManifold n .euclidean M} {S' : SmoothManifold n' .euclidean M'}
  {T : SmoothManifold m .euclidean N} {T' : SmoothManifold m .euclidean N'}
  {f : M → N} {f' : M' → N'}
  {g : RiemannianMetric S} {g' : RiemannianMetric S'}
  {h : RiemannianMetric T} {h' : RiemannianMetric T'}
  {D : EmbeddedSubmanifold S T f g h} {D' : EmbeddedSubmanifold S' T' f' g' h'}
  {b : ℝ} (c : NormalSegment D b) (c' : NormalSegment D' b)

/-- The ambient metric restricted to the radial perpendicular fiber. -/
def radialPairing (t : Icc (0 : ℝ) b) (x y : c.radialPerpendicular t) : ℝ :=
  pairing h (c.segment.phase t).1 x.val y.val

/-- The quadratic form of the radial curvature operator. -/
def radialCurvature (t : Icc (0 : ℝ) b) (x : c.radialPerpendicular t) : ℝ :=
  let q := c.segment.phase t
  pairing h q.1 ((ambientCurvature D).val q.1 x.val q.2 q.2) x.val

/-- The initial tangent space as a subspace of the initial perpendicular fiber. -/
def initialTangentSpace : Submodule ℝ (c.radialPerpendicular c.segment.left) :=
  (initialTangent D c.point).comap
    (c.initialFiber.toLinearMap.comp (c.radialPerpendicular c.segment.left).subtype)

/-- Evaluate the initial shape quadratic form using the tangential projection.
On the initial tangent space this is the shape form under the isometry df. -/
def initialShape (x : c.radialPerpendicular c.segment.left) : ℝ :=
  let y := Specs.Geo0702.Immersion.ImmersionData.tangentProjection D.immersion
    D.geometry.ambientMetric D.geometry.splitting c.point (c.initialFiber x.val)
  pairing g c.point (D.geometry.shape c.point c.normal y) y

/-- A perpendicular field is parallel if its covariant derivative vanishes on
the closed interval, with within derivatives at the endpoints. -/
def IsParallel (X : ∀ t, c.radialPerpendicular t) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) b,
    HasCovariantDerivativeWithinAt D.geometry.ambientLeviCivita
      (fun s => (c.segment.phaseRepresentative s).1)
      (c.segment.fieldRepresentative (fun s => (X s).val)) (Icc 0 b) t 0

/-- A family of perpendicular fiber isometries intertwining parallel fields. -/
structure ParallelIsometry where
  equiv : ∀ t, c.radialPerpendicular t ≃ₗ[ℝ] c'.radialPerpendicular t
  preservesPairing : ∀ t x y, radialPairing c' t (equiv t x) (equiv t y) = radialPairing c t x y
  parallel : ∀ X, IsParallel c X → IsParallel c' (fun t => equiv t (X t))

/-- The bounds for one specified parallel identification of perpendicular fibers. -/
def MatchedComparison (P : ParallelIsometry c c') : Prop :=
  (∀ x ∈ initialTangentSpace c, P.equiv c.segment.left x ∈ initialTangentSpace c') ∧
  (∀ t x, radialCurvature c t x ≤ radialCurvature c' t (P.equiv t x)) ∧
  (∀ x ∈ initialTangentSpace c, initialShape c x ≤ initialShape c' (P.equiv c.segment.left x))

/-- The two quadratic bounds with independent unit directions on the two sides. -/
def IndependentComparison : Prop :=
  (∀ t (x : c.radialPerpendicular t) (y : c'.radialPerpendicular t),
    radialPairing c t x x = 1 → radialPairing c' t y y = 1 →
      radialCurvature c t x ≤ radialCurvature c' t y) ∧
  (∀ (x : initialTangentSpace c) (y : initialTangentSpace c'),
    radialPairing c c.segment.left x.val x.val = 1 →
    radialPairing c' c'.segment.left y.val y.val = 1 →
      initialShape c x.val ≤ initialShape c' y.val)

abbrev radialPairingType := type_of% (@radialPairing.{u})
abbrev radialCurvatureType := type_of% (@radialCurvature.{u})
abbrev initialTangentSpaceType := type_of% (@initialTangentSpace.{u})
abbrev initialShapeType := type_of% (@initialShape.{u})
abbrev IsParallelType := type_of% (@IsParallel.{u})
abbrev ParallelIsometryType := type_of% (@ParallelIsometry.{u})
abbrev parallelIsometryValue := @ParallelIsometry
abbrev MatchedComparisonType := type_of% (@MatchedComparison.{u})
abbrev IndependentComparisonType := type_of% (@IndependentComparison.{u})

end Specs.Geo0702.Focal.RauchData
