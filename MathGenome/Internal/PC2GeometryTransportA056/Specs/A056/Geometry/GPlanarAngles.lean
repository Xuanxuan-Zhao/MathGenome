import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPlanarIncidence
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

namespace A056.Geometry.GPlanarAnglesSpec

def counts : Prop :=
  ∀ {C : Set (Set (E 2))} {P : Set (E 2)}, IsTriangulation C P →
    Convex ℝ P → (interior P).Nonempty →
    let n := (complexVertices C).ncard
    let h := (complexVertices C ∩ frontier P).ncard
    let e := complexFaceCount C 1
    let f := complexFaceCount C 2
    {F ∈ C | affineDim F = 1 ∧ F ⊆ frontier P}.ncard = h ∧
    3 * f + h = 2 * e ∧
    (f : ℝ) * Real.pi = 2 * ((n : ℝ) - h) * Real.pi + ((h : ℝ) - 2) * Real.pi

def subdivision : Prop :=
  ∀ a x b : E 2, Sbtw ℝ a x b → EuclideanGeometry.angle a x b = Real.pi

end A056.Geometry.GPlanarAnglesSpec
