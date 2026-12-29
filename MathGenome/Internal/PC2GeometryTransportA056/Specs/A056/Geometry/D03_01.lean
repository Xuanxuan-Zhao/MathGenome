import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GComplexData
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace A056.Geometry.D03_01Spec

def planarTriangulations : Prop :=
  ∀ {P : Set (E 2)}, P.Finite → ¬ Collinear ℝ P →
    (∃ C, IsTriangulation C (convexHull ℝ P) ∧ complexVertices C = P) ∧
    ∀ C, IsTriangulation C (convexHull ℝ P) → complexVertices C = P →
      let n := P.ncard
      let h := (P ∩ frontier (convexHull ℝ P)).ncard
      let e := complexFaceCount C 1
      let f := complexFaceCount C 2
      e + h + 3 = 3 * n ∧ f + h + 2 = 2 * n ∧ n + f = e + 1

end A056.Geometry.D03_01Spec
