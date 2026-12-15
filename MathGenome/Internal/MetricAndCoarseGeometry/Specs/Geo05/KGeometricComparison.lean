import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KTriangles

set_option autoImplicit false

noncomputable section

open scoped ENNReal Topology
open unitInterval

namespace Geo05.KGeometricComparisonSpec

open KPlanes (Flat Spherical Hyperbolic Direction)
open InnerProductGeometry (angle)
open Specs.Geo05.KModels
open KTriangles.Spec (HasLengths modelDist)
open SegmentSpec (GeodesicTriangle UnitSegment)

universe u

/-- Angle between two radial directions after an isometric relocation of the vertex. -/
def polarAngle {Y : Type} (d : Y → Y → ℝ) (pole : Y)
    (polar : ℝ → Direction → Y) (radius : ℝ → Prop)
    (p x y : Y) (θ : ℝ) : Prop :=
  ∃ (e : Y ≃ Y) (r s : ℝ) (v w : Direction),
    (∀ a b, d (e a) (e b) = d a b) ∧ e p = pole ∧
    radius r ∧ radius s ∧ e x = polar r v ∧ e y = polar s w ∧
    θ = angle v.val w.val

/-- The ordinary included angle at the first vertex of a model triangle.
The angle is used on triangles with positive legs and perimeter below the cutoff. -/
def modelAngleAt (k : ℝ) : KPlanes.Spec.modelPlane k → KPlanes.Spec.modelPlane k →
    KPlanes.Spec.modelPlane k → ℝ → Prop := by
  unfold KPlanes.Spec.modelPlane
  split
  · exact fun p x y : Flat => fun θ => θ = angle (x - p) (y - p)
  · split
    · exact polarAngle (KPlanes.Spec.sphericalDist k) (KPlanes.Spec.sphericalPole k)
        (KPlanes.Spec.sphericalPolar k) (fun r => 0 ≤ r ∧ r < Real.pi)
    · exact polarAngle (KPlanes.Spec.hyperbolicDist k) (KPlanes.Spec.hyperbolicPole k)
        (KPlanes.Spec.hyperbolicPolar k) (0 ≤ ·)

/-- A model triangle with the labelled side lengths of the given metric triple. -/
abbrev Matches {X : Type u} [MetricSpace X] {Y : Type} [MetricSpace Y]
    (v : Fin 3 → X) (M : GeodesicTriangle Y) : Prop :=
  HasLengths M.v (dist (v 0) (v 1)) (dist (v 0) (v 2)) (dist (v 1) (v 2))

variable {X : Type u} [MetricSpace X]

/-- Upper comparison with actual model side points. The common fraction of the
equal side lengths gives the same arclength in both spaces. -/
def geometricUpperComparison (k : ℝ) [MetricSpace (KPlanes.Spec.modelPlane k)]
    (T : GeodesicTriangle X) : Prop :=
  ∀ M : GeodesicTriangle (KPlanes.Spec.modelPlane k), Matches T.v M →
    ∀ (i j : Fin 3) (s t : I),
      dist ((T.side i).val s) ((T.side j).val t) ≤ dist ((M.side i).val s) ((M.side j).val t)

def geometricCAT (k : ℝ) [MetricSpace (KPlanes.Spec.modelPlane k)] (X : Type u)
    [MetricSpace X] : Prop :=
  (∀ x y : X, ENNReal.ofReal (dist x y) < DValue k → Nonempty (UnitSegment x y)) ∧
    ∀ T : GeodesicTriangle X, ENNReal.ofReal T.perimeter < 2 * DValue k →
      geometricUpperComparison k T

/-- An angle at the first vertex of an actual model triangle for the ordered triple. -/
def comparisonModelAngle (k : ℝ) [MetricSpace (KPlanes.Spec.modelPlane k)]
    (p x y : X) (θ : ℝ) : Prop :=
  angleDefinedValue k (dist p x) (dist p y) (dist x y) ∧
    ∃ M : GeodesicTriangle (KPlanes.Spec.modelPlane k),
      Matches ![p, x, y] M ∧ modelAngleAt k (M.v 0) (M.v 1) (M.v 2) θ

/-- Lower comparison tests three model triangles for each quadruple in the subset.
Membership restricts the vertices and every length uses the ambient metric. -/
def geometricCBBOn (k : ℝ) [MetricSpace (KPlanes.Spec.modelPlane k)] (U : Set X) : Prop :=
  ∀ p x y z : X, p ∈ U → x ∈ U → y ∈ U → z ∈ U →
    ∀ α β γ : ℝ,
      comparisonModelAngle k p x y α →
      comparisonModelAngle k p y z β →
      comparisonModelAngle k p z x γ →
      α + β + γ ≤ 2 * Real.pi

def geometricCBB (k : ℝ) [MetricSpace (KPlanes.Spec.modelPlane k)] (X : Type u)
    [MetricSpace X] : Prop :=
  geometricCBBOn k (Set.univ : Set X)

def geometricLocallyCBB (k : ℝ) [MetricSpace (KPlanes.Spec.modelPlane k)] (X : Type u)
    [MetricSpace X] : Prop :=
  ∀ p : X, ∃ U : Set X, U ∈ 𝓝 p ∧ geometricCBBOn k U

/-- The points compared at a common fraction have equal arclength from either
end of the corresponding sides. -/
def matchingArclength : Prop :=
  ∀ {X : Type u} [MetricSpace X] {Y : Type} [MetricSpace Y]
    (T : GeodesicTriangle X) (M : GeodesicTriangle Y), Matches T.v M →
    ∀ (i : Fin 3) (t : I),
      dist (T.v i) ((T.side i).val t) = dist (M.v i) ((M.side i).val t) ∧
      dist (T.v (i + 1)) ((T.side i).val t) = dist (M.v (i + 1)) ((M.side i).val t)

def modelSideDistance_eq : Prop :=
  ∀ {X : Type u} [MetricSpace X] (k : ℝ) (m : MetricSpace (KPlanes.Spec.modelPlane k)),
    m.toDist.dist = modelDist k →
    letI := m
    ∀ (T : GeodesicTriangle X) (M : GeodesicTriangle (KPlanes.Spec.modelPlane k)),
      ENNReal.ofReal T.perimeter < 2 * DValue k → Matches T.v M →
      ∀ (i j : Fin 3) (s t : I),
        dist ((M.side i).val s) ((M.side j).val t) =
          ComparisonSpec.modelSideDistance k T.v i j s t

def modelAngleAt_iff : Prop :=
  ∀ (k : ℝ) (p x y : KPlanes.Spec.modelPlane k) (θ : ℝ),
    let d := modelDist k
    angleDefinedValue k (d p x) (d p y) (d x y) →
      (modelAngleAt k p x y θ ↔ θ = comparisonAngleValue k (d p x) (d p y) (d x y))

def comparisonModelAngle_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] (k : ℝ) (m : MetricSpace (KPlanes.Spec.modelPlane k)),
    m.toDist.dist = modelDist k →
    letI := m
    ∀ (p x y : X) (θ : ℝ), comparisonModelAngle k p x y θ ↔
      angleDefinedValue k (dist p x) (dist p y) (dist x y) ∧
        θ = comparisonAngleValue k (dist p x) (dist p y) (dist x y)

def upperComparison_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] (k : ℝ) (m : MetricSpace (KPlanes.Spec.modelPlane k)),
    m.toDist.dist = modelDist k →
    letI := m
    ∀ T : GeodesicTriangle X, ENNReal.ofReal T.perimeter < 2 * DValue k →
      (ComparisonSpec.upperComparison k T ↔ geometricUpperComparison k T)

def cat_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] (k : ℝ) (m : MetricSpace (KPlanes.Spec.modelPlane k)),
    m.toDist.dist = modelDist k →
    letI := m
    ComparisonSpec.cat k X ↔ geometricCAT k X

def cbbOn_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] (k : ℝ) (m : MetricSpace (KPlanes.Spec.modelPlane k)),
    m.toDist.dist = modelDist k →
    letI := m
    ∀ U : Set X, ComparisonSpec.cbbOn k U ↔ geometricCBBOn k U

def cbb_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] (k : ℝ) (m : MetricSpace (KPlanes.Spec.modelPlane k)),
    m.toDist.dist = modelDist k →
    letI := m
    ComparisonSpec.cbb k X ↔ geometricCBB k X

def locallyCBB_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] (k : ℝ) (m : MetricSpace (KPlanes.Spec.modelPlane k)),
    m.toDist.dist = modelDist k →
    letI := m
    ComparisonSpec.locallyCBB k X ↔ geometricLocallyCBB k X

end Geo05.KGeometricComparisonSpec
