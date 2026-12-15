import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import Mathlib.Topology.MetricSpace.GromovProduct
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Slimness and the metric inequalities in D01.01. -/

open Set unitInterval

namespace Geo05.HSlimSpec

universe u

variable {X : Type u} [MetricSpace X]

def triangleSideType := ∀ {X : Type u} [MetricSpace X],
  SegmentSpec.GeodesicTriangle X → Fin 3 → Set X

/-- The image of the chosen side from label `i` to label `i + 1`. -/
def triangleSide (T : SegmentSpec.GeodesicTriangle X) (i : Fin 3) : Set X :=
  Set.range (fun t : I => (T.side i).val t)

def otherTriangleSidesType := ∀ {X : Type u} [MetricSpace X],
  SegmentSpec.GeodesicTriangle X → Fin 3 → Set X

/-- The union of the two sides with labels distinct from `i`. -/
def otherTriangleSides (T : SegmentSpec.GeodesicTriangle X) (i : Fin 3) : Set X :=
  ⋃ j : {j : Fin 3 // j ≠ i}, triangleSide T j.val

def SlimTriangleType := ∀ {X : Type u} [MetricSpace X],
  SegmentSpec.GeodesicTriangle X → ℝ → Prop

/-- Each point on each side has a point within `δ` on one of the other sides. -/
def SlimTriangle (T : SegmentSpec.GeodesicTriangle X) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ i, ∀ p ∈ triangleSide T i,
    ∃ q ∈ otherTriangleSides T i, dist p q ≤ δ

def UniformlySlimType := ∀ (X : Type u) [MetricSpace X], ℝ → Prop

/-- One nonnegative bound works for every choice of labelled geodesic triangle. -/
def UniformlySlim (X : Type u) [MetricSpace X] (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ T : SegmentSpec.GeodesicTriangle X, SlimTriangle T δ

def HyperbolicType := ∀ (X : Type u) [MetricSpace X], Prop

/-- Geodesicity together with uniform slimness of all geodesic triangles. -/
def Hyperbolic (X : Type u) [MetricSpace X] : Prop :=
  SegmentSpec.Geodesic X ∧ ∃ δ : ℝ, UniformlySlim X δ

def ProductInequalityType := ∀ {X : Type u} [MetricSpace X], X → ℝ → Prop

/-- The Gromov product inequality at the specified basepoint. -/
def ProductInequality (o : X) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∀ x y z : X,
    Metric.gromovProduct o x z ≥
      min (Metric.gromovProduct o x y) (Metric.gromovProduct o y z) - κ

def FourPointType := ∀ (X : Type u) [MetricSpace X], ℝ → Prop

/-- Every opposite distance sum is bounded by the maximum of the other two, with error `C`. -/
def FourPoint (X : Type u) [MetricSpace X] (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ a b c d : X,
    dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c) + C

/-- The witness formulation agrees with membership in the closed distance neighborhood. -/
def slimTriangle_iff_infDist : Prop :=
  ∀ {X : Type u} [MetricSpace X] (T : SegmentSpec.GeodesicTriangle X) (δ : ℝ),
    SlimTriangle T δ ↔
      0 ≤ δ ∧ ∀ i, ∀ p ∈ triangleSide T i, Metric.infDist p (otherTriangleSides T i) ≤ δ

end Geo05.HSlimSpec
