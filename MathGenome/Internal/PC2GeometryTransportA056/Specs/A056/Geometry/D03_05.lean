import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GDualEdges
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GDualFaces
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLowerSubdivision

namespace A056.Geometry.D03_05Spec
open Delaunay

/-- Count geometric cells, edges and vertices once each, without any boundedness filter. -/
def complexity : Prop :=
  ∀ {P : Set (E 2)}, Admissible P →
    let C := subdivision P
    let edges := {S : Set (E 2) | ∃ p q, DualEdge P p q ∧ S = cell P p ∩ cell P q}
    let regions := cell P '' P
    (complexVertices C).ncard + complexFaceCount C 1 + complexFaceCount C 2 ≤ 6 * P.ncard ∧
    (voronoiVertices P).Finite ∧ edges.Finite ∧ regions.Finite ∧
    (voronoiVertices P).ncard + edges.ncard + regions.ncard ≤ 6 * P.ncard

def planarDuality : Prop :=
  GLowerSubdivisionSpec.cells ∧ GLowerSubdivisionSpec.lowerComplex ∧
  GDualEdgesSpec.dualEdges ∧ GDualFacesSpec.vertexCriterion ∧
  GDualFacesSpec.dualFaces ∧ GDualFacesSpec.emptyCircle ∧
  GDualFacesSpec.uniqueTriangulation ∧ complexity

end A056.Geometry.D03_05Spec
