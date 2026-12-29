import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GDelaunayData

namespace A056.Geometry.GDualFacesSpec
open Delaunay

def vertexCriterion : Prop :=
  ∀ {P : Set (E 2)}, Admissible P → ∀ x : E 2,
    (x ∈ voronoiVertices P ↔ 3 ≤ (nearestSites P x).ncard) ∧
    ∀ p ∈ P, x ∈ (cell P p).extremePoints ℝ ↔
      p ∈ nearestSites P x ∧ 3 ≤ (nearestSites P x).ncard

def dualFaces : Prop :=
  ∀ {P : Set (E 2)}, Admissible P →
    Set.BijOn (fun x => convexHull ℝ (nearestSites P x)) (voronoiVertices P)
      {F ∈ subdivision P | affineDim F = 2} ∧
    ∀ x ∈ voronoiVertices P,
      (convexHull ℝ (nearestSites P x)).extremePoints ℝ = nearestSites P x ∧
      P ∩ convexHull ℝ (nearestSites P x) = nearestSites P x

def emptyCircle : Prop :=
  ∀ {P : Set (E 2)}, Admissible P → ∀ F : Set (E 2),
    (F ∈ subdivision P ∧ affineDim F = 2) ↔
      ∃ (x : E 2) (r : ℝ), 0 < r ∧ (∀ p ∈ P, r ≤ ‖x-p‖) ∧
        3 ≤ {p ∈ P | ‖x-p‖ = r}.ncard ∧ F = convexHull ℝ {p ∈ P | ‖x-p‖ = r}

def uniqueTriangulation : Prop :=
  ∀ {P : Set (E 2)}, Admissible P →
    (∀ (x : E 2) (r : ℝ), {p ∈ P | ‖x-p‖ = r}.ncard ≤ 3) →
    let good := fun C : Set (Set (E 2)) =>
      IsTriangulation C (convexHull ℝ P) ∧ complexVertices C = P ∧
        ∀ F ∈ C, affineDim F = 2 → ∃ (x : E 2) (r : ℝ),
          (∀ p ∈ F.extremePoints ℝ, ‖x-p‖ = r) ∧ ∀ p ∈ P, r ≤ ‖x-p‖
    good (subdivision P) ∧ ∀ C, good C → C = subdivision P

end A056.Geometry.GDualFacesSpec
