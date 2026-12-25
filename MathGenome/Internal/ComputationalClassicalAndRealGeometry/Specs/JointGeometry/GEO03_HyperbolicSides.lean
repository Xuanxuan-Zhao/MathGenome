import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_LorentzDistance
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The side identities for finite geodesic triangles of curvature `-1`. -/
set_option autoImplicit false
noncomputable section

namespace JointGeometry.HyperbolicSideSpecs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.LeviCivitaData P202.MetricData P202.ModelPolarData
open P202.HyperboloidData (Ambient)
open SpaceFormSpecs

abbrev Point := Hyperboloid 2

/-- The side length from the unit hyperboloid distance formula. -/
def side (p q : Point) : ℝ := Real.arcosh (-lorentz p.val q.val)

/-- The radial direction at `p` pointing toward `q`, for distinct endpoints. -/
def direction (p q : Point) : Ambient 2 :=
  (Real.sinh (side p q))⁻¹ • (q.val - Real.cosh (side p q) • p.val)

/-- The interior angle at the first vertex. -/
def angle (p q r : Point) : ℝ := Real.arccos (lorentz (direction p q) (direction p r))

/-- The ambient determinant, with the time coordinate first and vertices as columns. -/
def vertexDet (p q r : Ambient 2) : ℝ :=
  Matrix.det ![![p.2, q.2, r.2], ![p.1 0, q.1 0, r.1 0], ![p.1 1, q.1 1, r.1 1]]

/-- No complete hyperbolic geodesic contains the three vertices, expressed
using the Lorentz sections of the unit hyperboloid. -/
def Noncollinear (p q r : Point) : Prop :=
  ¬ ∃ W : Submodule ℝ (Ambient 2), LorentzDistanceSpecs.IsLorentzPlane W ∧
    p.val ∈ W ∧ q.val ∈ W ∧ r.val ∈ W

def sideType := Point → Point → ℝ
def sideValue : sideType := side
def directionType := Point → Point → Ambient 2
def directionValue : directionType := direction
def angleType := Point → Point → Point → ℝ
def angleValue : angleType := angle
def vertexDetType := Ambient 2 → Ambient 2 → Ambient 2 → ℝ
def vertexDetValue : vertexDetType := vertexDet
def NoncollinearType := Point → Point → Point → Prop
def NoncollinearValue : NoncollinearType := Noncollinear

def side_eq_distanceType : Prop :=
  ∀ {S : SmoothManifold 2 .euclidean Point} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)},
    HasProjectionChart S → IsInducedHyperboloidMetric g → IsLeviCivita g C →
    ∀ p q : Point, side p q = lengthDistance g p q

def noncollinear_iff_no_geodesicType : Prop :=
  ∀ {S : SmoothManifold 2 .euclidean Point} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)},
    HasProjectionChart S → IsInducedHyperboloidMetric g → IsLeviCivita g C →
    ∀ p q r : Point, Noncollinear p q r ↔
      ¬ ∃ L : Set Point, IsGeodesicLine g C L ∧ p ∈ L ∧ q ∈ L ∧ r ∈ L

def direction_specType : Prop :=
  ∀ p q : Point, p ≠ q →
    lorentz p.val (direction p q) = 0 ∧ lorentz (direction p q) (direction p q) = 1 ∧
    q.val = Real.cosh (side p q) • p.val + Real.sinh (side p q) • direction p q

def angle_eq_tangent_angleType : Prop :=
  ∀ p q r : Point, p ≠ q → p ≠ r →
    ∃ (v w : ↥(hyperboloidTangentPlane p)) (hv : v.val ≠ 0) (hw : w.val ≠ 0),
      v.val = direction p q ∧ w.val = direction p r ∧
      angle p q r = hyperboloidAngle p v w hv hw

def noncollinear_iff_det_ne_zeroType : Prop :=
  ∀ p q r : Point, Noncollinear p q r ↔ vertexDet p.val q.val r.val ≠ 0

/-- The local identities and inequalities at one vertex. Universality over
ordered triples gives the three cyclic versions. -/
def at_vertexType : Prop :=
  ∀ p q r : Point, Noncollinear p q r →
    0 < side q r ∧ 0 < angle p q r ∧ angle p q r < Real.pi ∧
      Real.cosh (side q r) =
        Real.cosh (side r p) * Real.cosh (side p q) -
          Real.sinh (side r p) * Real.sinh (side p q) * Real.cos (angle p q r) ∧
      |vertexDet p.val q.val r.val| =
        Real.sinh (side r p) * Real.sinh (side p q) * Real.sin (angle p q r)

def sine_lawType : Prop :=
  ∀ p q r : Point, Noncollinear p q r →
    Real.sin (angle p q r) / Real.sinh (side q r) =
      Real.sin (angle q r p) / Real.sinh (side r p) ∧
    Real.sin (angle q r p) / Real.sinh (side r p) =
      Real.sin (angle r p q) / Real.sinh (side p q)

end JointGeometry.HyperbolicSideSpecs
