import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SphericalSides
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ChartRegionStokes
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.RiemannianVolume
import Mathlib.Analysis.Convex.Combination

/-! Central projection of the spherical triangle in GEO03-C05-02 and C05-03. -/
set_option autoImplicit false
noncomputable section

namespace JointGeometry.SphereChartSpecs

open JointGeometry.SpaceFormSpecs JointGeometry.SphericalTriangleSpecs
open JointGeometry.RoundModelSpecs (IsRound)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.OrientationData
open P202.SpaceFormData (E EuclideanModel SphericalModel)
open P202.GeodesicData (Phase)
open Set
open scoped RealInnerProductSpace

abbrev Plane := Euclidean 2
abbrev Chart := ModelChart 2 .euclidean (Sphere 2)

def point (y : Plane) : ModelSpace 2 .euclidean := ⟨y, mem_univ _⟩

def hemisphere (w : E 3) : Set (Sphere 2) := {p | 0 < ⟪w, p.val⟫}

def project (w : E 3) (L : E 3 →L[ℝ] Plane) (x : E 3) : Plane :=
  L (⟪w, x⟫⁻¹ • x - w)

def planeLift (w : E 3) (J : Plane →L[ℝ] E 3) (y : Plane) : E 3 :=
  w + J y

def normalize (x : E 3) : E 3 := ‖x‖⁻¹ • x

def ambientDet (p u v : E 3) : ℝ :=
  Matrix.det (fun i j : Fin 3 => (![p, u, v] i) j)

/-- A chart on the containing hemisphere, with the tangent plane centered at its pole. -/
structure Gnomonic (T : Triangle) (w : E 3) (L : E 3 →L[ℝ] Plane)
    (J : Plane →L[ℝ] E 3) (c : Chart) : Prop where
  pole_unit : ‖w‖ = 1
  tangent : ∀ y, ⟪w, J y⟫ = 0
  coordinates : ∀ y, L (J y) = y
  source : c.source = hemisphere w
  target : c.target = univ
  contains : region T ⊆ c.source
  vertices : ∀ i, T.vertex i ∈ c.source
  forward : ∀ p ∈ c.source, (c p).val = project w L p.val
  inverse : ∀ y : Plane, (c.symm (point y)).val = normalize (planeLift w J y)

/-- The usual affine triangle and its three straight edges in the chart. -/
structure TriangleImage (T : Triangle) (c : Chart) : Prop where
  independent : AffineIndependent ℝ (fun i => (c (T.vertex i)).val)
  region_image : (fun p => (c p).val) '' region T =
    convexHull ℝ (range (fun i => (c (T.vertex i)).val))
  interior_image : (fun p => (c p).val) '' interior T =
    _root_.interior (convexHull ℝ (range (fun i => (c (T.vertex i)).val)))
  side_image : ∀ i, (fun p => (c p).val) '' side T i =
    segment ℝ (c (T.vertex (i + 1))).val (c (T.vertex (i + 2))).val

/-- The straight-edge parametrization lifts regularly, with the outward-from-vertex
tangent rays of the incident minor arcs. -/
def EdgeRegular (T : Triangle) (c : Chart) : Prop :=
  ∀ i j : Fin 3, i ≠ j →
    let edge := fun t : ℝ => (c.symm (point (AffineMap.lineMap
      (c (T.vertex i)).val (c (T.vertex j)).val t))).val
    (∀ t ∈ Icc (0 : ℝ) 1, ∃ v ≠ 0, HasDerivAt edge v t) ∧
      ∃ k : ℝ, 0 < k ∧ HasDerivAt edge (k • sideTangent T i j) 0

/-- Positive chart for the sphere orientation induced by the outward normal
and an ambient orientation sign. -/
def OutwardPositive {A : EuclideanModel 3} (B : SphericalModel 2 1 A)
    (c : Chart) (hc : c ∈ B.manifold.smoothStructure.val) : Prop :=
  ∃ (s : ℝ) (o : Orientation B.manifold), (s = 1 ∨ s = -1) ∧
    (∀ p (u v : TangentSpace B.manifold p),
      IsPositive (o.val p) (exteriorPower.ιMulti ℝ 2 ![u, v]) ↔
        0 < s * ambientDet p.val (B.ambientVector p u) (B.ambientVector p v)) ∧
    P202Specs.ChartRegionStokes.PositiveChart (P202.VolumeData.cotangentBundle B.manifold) o c hc

namespace Expected

def exists_chartType : Prop :=
  ∀ T : Triangle, ∃ (w : E 3) (L : E 3 →L[ℝ] Plane) (J : Plane →L[ℝ] E 3)
    (c : Chart), Gnomonic T w L J c ∧ TriangleImage T c ∧ EdgeRegular T c

def exists_round_chartType : Prop :=
  ∃ (A : EuclideanModel 3) (B : SphericalModel 2 1 A), IsRound B ∧
    ∀ T : Triangle, ∃ (w : E 3) (L : E 3 →L[ℝ] Plane) (J : Plane →L[ℝ] E 3)
      (c : Chart) (hc : c ∈ B.manifold.smoothStructure.val),
      OutwardPositive B c hc ∧ Gnomonic T w L J c ∧ TriangleImage T c ∧ EdgeRegular T c ∧
      ∀ i : Fin 3,
        ∃ γ : ℝ → Phase B.manifold,
          IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ ∧
          IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection
            (T.vertex (i + 1)) (T.vertex (i + 2)) (sideLength T i) γ ∧
          B.ambientVector (γ 0).1 (γ 0).2 = sideTangent T (i + 1) (i + 2) ∧
          side T i = (fun t => (γ t).1) '' Icc 0 (sideLength T i)

end Expected
end JointGeometry.SphereChartSpecs
