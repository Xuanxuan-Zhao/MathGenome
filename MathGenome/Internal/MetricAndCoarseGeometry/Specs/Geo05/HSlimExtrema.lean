import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlimFunction

/-! Extremal properties of triangle slimness and the perimeter bound in D02.04. -/

namespace Geo05.HSlimExtremaSpec

open Set SegmentSpec HSlimSpec HSlimFunctionSpec

universe u

def slimTriangle_iff_triangleSlimness_le : Prop :=
  ∀ {X : Type u} [MetricSpace X] (T : GeodesicTriangle X) (δ : ℝ),
    SlimTriangle T δ ↔ triangleSlimness T ≤ δ

def exists_triangleSlimness_eq_dist : Prop :=
  ∀ {X : Type u} [MetricSpace X] (T : GeodesicTriangle X),
    ∃ (i : Fin 3) (p q : X), p ∈ triangleSide T i ∧ q ∈ otherTriangleSides T i ∧
      triangleSlimness T = Metric.infDist p (otherTriangleSides T i) ∧
      Metric.infDist p (otherTriangleSides T i) = dist p q

def exists_zero_perimeter_triangle : Prop :=
  ∀ {X : Type u} [MetricSpace X] (x : X),
    ∃ T : GeodesicTriangle X, (∀ i, T.v i = x) ∧ T.perimeter = 0 ∧ triangleSlimness T = 0

def slimnessFunction_bounds : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X] (t : ℝ), 0 ≤ t →
    0 ≤ slimnessFunction X t ∧ slimnessFunction X t ≤ t

def monotoneOn_slimnessFunction : Prop :=
  ∀ {X : Type u} [MetricSpace X],
    MonotoneOn (slimnessFunction X) (Ici 0)

def triangleSlimness_le_slimnessFunction : Prop :=
  ∀ {X : Type u} [MetricSpace X] (T : GeodesicTriangle X) (t : ℝ), T.perimeter ≤ t →
    triangleSlimness T ≤ slimnessFunction X t

def exists_triangleSlimness_gt_sub : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X] (t ε : ℝ), 0 ≤ t → 0 < ε →
    ∃ T : GeodesicTriangle X, T.perimeter ≤ t ∧ slimnessFunction X t - ε < triangleSlimness T

def hyperbolic_iff_bddAbove_slimnessFunction : Prop :=
  ∀ {X : Type u} [MetricSpace X],
    Geodesic X → (Hyperbolic X ↔ BddAbove (slimnessFunction X '' Ici 0))

end Geo05.HSlimExtremaSpec
