import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GDelaunayData

namespace A056.Geometry.GLowerSubdivisionSpec
open Delaunay

def cells : Prop :=
  ∀ {P : Set (E 2)}, Admissible P →
    (∀ p ∈ P, IsPolyhedron (cell P p) ∧ Convex ℝ (cell P p) ∧ p ∈ interior (cell P p)) ∧
    (⋃ p ∈ P, cell P p) = Set.univ ∧
    P.Pairwise (fun p q => Disjoint (interior (cell P p)) (interior (cell P q)))

def contacts : Prop :=
  ∀ {P : Set (E 2)}, Admissible P → ∀ (x : E 2) (b : ℝ),
    (∀ u ∈ liftedHull P, planeHeight x b u.fst ≤ u.snd) →
    (contact P x b).Nonempty →
    {p ∈ P | liftSite p ∈ contact P x b} = nearestSites P x ∧
    contact P x b = convexHull ℝ (liftSite '' nearestSites P x)

def lowerVertex : Prop :=
  ∀ {P : Set (E 2)}, Admissible P → ∀ p ∈ P,
    LowerFace P {liftSite p} ∧ liftSite p ∈ (liftedHull P).extremePoints ℝ

def lowerComplex : Prop :=
  ∀ {P : Set (E 2)}, Admissible P →
    IsPolytopeComplex (subdivision P) ∧
    complexSupport (subdivision P) = convexHull ℝ P ∧ complexVertices (subdivision P) = P

def cocircular : Prop :=
  ∀ {P : Set (E 2)}, Admissible P → ∀ (x : E 2) (r : ℝ), (∀ p ∈ P, ‖x - p‖ = r) →
    LowerFace P (liftedHull P) ∧ convexHull ℝ P ∈ subdivision P

end A056.Geometry.GLowerSubdivisionSpec
