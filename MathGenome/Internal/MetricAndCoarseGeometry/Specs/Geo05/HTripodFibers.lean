import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HTripod

/-! The metric and fibers of the labelled triangle comparison in D01.01. -/

open Set

namespace Geo05.HTripodFiberSpec

open SegmentSpec HTripodSpec

universe u

def tripodLegLength_nonneg : Prop :=
  ∀ {X : Type u} [MetricSpace X] (T : GeodesicTriangle X) (i : Fin 3),
    0 ≤ tripodLegLength T i

def tripodLegLength_add : Prop :=
  ∀ {X : Type u} [MetricSpace X] (T : GeodesicTriangle X) (i : Fin 3),
    tripodLegLength T i + tripodLegLength T (i + 1) = dist (T.v i) (T.v (i + 1))

def tripodComparison_surjective : Prop :=
  ∀ {X : Type u} [MetricSpace X] (T : GeodesicTriangle X),
    Function.Surjective (tripodComparison T)

def tripodComparison_isometry : Prop :=
  ∀ {X : Type u} [MetricSpace X] (T : GeodesicTriangle X) (i : Fin 3),
    Isometry (fun r : ArcInterval (T.v i) (T.v (i + 1)) => tripodComparison T ⟨i, r⟩)

/-- The common label of side i and side i+1 is i+1.
Every unordered pair of distinct sides occurs in this cyclic order. -/
def tripodComparison_adjacent_eq_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] (T : GeodesicTriangle X) (i : Fin 3)
    (r : ArcInterval (T.v i) (T.v (i + 1)))
    (s : ArcInterval (T.v (i + 1)) (T.v (i + 1 + 1))),
    tripodComparison T ⟨i, r⟩ = tripodComparison T ⟨i + 1, s⟩ ↔
      dist (T.v i) (T.v (i + 1)) - (r : ℝ) = (s : ℝ) ∧
      (s : ℝ) ≤ tripodLegLength T (i + 1)

/-- Every tripod point is represented on two distinct labelled sides. -/
def tripodComparison_two_sides : Prop :=
  ∀ {X : Type u} [MetricSpace X] (T : GeodesicTriangle X) (z : MetricTripod T),
    ∃ p q : TriangleSideParameter T,
      p.1 ≠ q.1 ∧ tripodComparison T p = z ∧ tripodComparison T q = z

/-- The forward arclength and remaining arclength are the distances to the endpoints. -/
def triangleSidePoint_dist_endpoints : Prop :=
  ∀ {X : Type u} [MetricSpace X] (T : GeodesicTriangle X) (i : Fin 3)
    (r : ArcInterval (T.v i) (T.v (i + 1))),
    dist (T.v i) (triangleSidePoint T ⟨i, r⟩) = (r : ℝ) ∧
    dist (T.v (i + 1)) (triangleSidePoint T ⟨i, r⟩) =
      dist (T.v i) (T.v (i + 1)) - (r : ℝ)

/-- The bound on fibers is precisely the bound for equal times on a common leg. -/
def uniformTripodFiberBound_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X], Geodesic X → ∀ τ : ℝ,
    UniformTripodFiberBound X τ ↔
      0 ≤ τ ∧ ∀ (o x y : X) (α : UnitSegment o x) (β : UnitSegment o y)
        (t : ArcInterval o x) (s : ArcInterval o y),
        (t : ℝ) = (s : ℝ) → (t : ℝ) ≤ Metric.gromovProduct o x y →
        dist (α.val t) (β.val s) ≤ τ

end Geo05.HTripodFiberSpec
