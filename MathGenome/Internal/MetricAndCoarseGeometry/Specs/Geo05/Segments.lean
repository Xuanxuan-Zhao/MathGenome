import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Geometry.CAT0Spaces
import Mathlib.Topology.ContinuousMap.Compact

/-! Shared definitions and specifications for the geodesic objects of GEO-05. -/

open Set unitInterval

namespace Geo05.SegmentSpec

universe u

variable {X : Type u} [MetricSpace X]

abbrev GeodesicSegment (x y : X) :=
  LinearAlgebraicGroups.Geometry.GeodesicSegment x y

abbrev GeodesicConvex (C : Set X) : Prop :=
  LinearAlgebraicGroups.Geometry.GeodesicConvex C

/-- Arclength parameters for a segment with endpoints `x` and `y`. -/
abbrev ArcInterval (x y : X) := Icc (0 : ℝ) (dist x y)

def arcStart (x y : X) : ArcInterval x y := ⟨0, le_rfl, dist_nonneg⟩

def arcEnd (x y : X) : ArcInterval x y := ⟨dist x y, dist_nonneg, le_rfl⟩

/-- Unit-speed segments with ordered endpoints. -/
def UnitSegment (x y : X) :=
  {f : ArcInterval x y → X // Isometry f ∧ f (arcStart x y) = x ∧ f (arcEnd x y) = y}

/-- Unit-speed rays with prescribed origin. -/
def GeodesicRay (o : X) :=
  {f : Ici (0 : ℝ) → X // Isometry f ∧ f ⟨0, by simp⟩ = o}

/-- Unit-speed lines. -/
def GeodesicLine (X : Type u) [MetricSpace X] :=
  {f : ℝ → X // Isometry f}

/-- Every ordered pair can be joined by a geodesic. -/
def Geodesic (X : Type u) [MetricSpace X] : Prop :=
  ∀ x y : X, Nonempty (UnitSegment x y)

/-- The ordered sides can be chosen independently, including at repeated vertices. -/
structure GeodesicTriangle (X : Type u) [MetricSpace X] where
  v : Fin 3 → X
  side : ∀ i : Fin 3, GeodesicSegment (v i) (v (i + 1))

def GeodesicTriangle.perimeter (T : GeodesicTriangle X) : ℝ :=
  ∑ i : Fin 3, dist (T.v i) (T.v (i + 1))

/-- The uniform metric on normalized segments with prescribed endpoints. -/
noncomputable instance segmentMetric (x y : X) : MetricSpace (GeodesicSegment x y) :=
  MetricSpace.induced (fun p => p.val.toContinuousMap)
    (fun _ _ h => Subtype.ext (Path.ext (congrArg (fun f : C(I, X) => (f : I → X)) h)))
    inferInstance

def arcParameter (x y : X) (t : I) : ArcInterval x y :=
  ⟨(t : ℝ) * dist x y, mul_nonneg t.property.1 dist_nonneg,
    mul_le_of_le_one_left dist_nonneg t.property.2⟩

/-- Reparametrization preserves evaluation at proportional arclength, also at length zero. -/
def segment_equiv : Prop :=
  ∀ {X : Type u} [MetricSpace X] (x y : X), ∃ e : UnitSegment x y ≃ GeodesicSegment x y,
    ∀ (p : UnitSegment x y) (t : I), (e p).val t = p.val (arcParameter x y t)

def geodesic_iff_normalized : Prop :=
  ∀ {X : Type u} [MetricSpace X], Geodesic X ↔ ∀ x y : X, Nonempty (GeodesicSegment x y)

def segment_dist_le_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] (x y : X) (p q : GeodesicSegment x y) (r : ℝ),
    dist p q ≤ r ↔ ∀ t : I, dist (p.val t) (q.val t) ≤ r

end Geo05.SegmentSpec

namespace Geo05.SegmentSpec

universe u

def GeodesicSegmentType := ∀ {X : Type u} [MetricSpace X], X → X → Type u

def GeodesicConvexType := ∀ {X : Type u} [MetricSpace X], Set X → Prop

def UnitSegmentType := ∀ {X : Type u} [MetricSpace X], X → X → Type u

def GeodesicRayType := ∀ {X : Type u} [MetricSpace X], X → Type u

def GeodesicLineType := ∀ (X : Type u) [MetricSpace X], Type u

def GeodesicType := ∀ (X : Type u) [MetricSpace X], Prop

abbrev GeodesicTriangleValue (X : Type u) [MetricSpace X] := GeodesicTriangle X

def GeodesicTriangleType := ∀ (X : Type u) [MetricSpace X], Type u

def GeodesicTriangle_perimeterType := ∀ {X : Type u} [MetricSpace X], GeodesicTriangle X → ℝ

def segmentMetricType := ∀ {X : Type u} [MetricSpace X], (x y : X) → MetricSpace (GeodesicSegment x y)

end Geo05.SegmentSpec
