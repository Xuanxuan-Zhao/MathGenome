import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeData
import Mathlib.Analysis.Convex.Hull

open scoped ENNReal
namespace A056.GLattice.Spec

def triangle_volume : Prop :=
  ∀ (a : E 2) (B : E 2 ≃ₗ[ℝ] E 2),
    euclideanVolume 2 (convexHull ℝ ({a, a + columns B 0, a + columns B 1} : Set (E 2))) =
      ENNReal.ofReal |B.toLinearMap.det| / 2

def primitive_triangle : Prop :=
  ∀ (a b c : E 2), a ∈ integerGrid → b ∈ integerGrid → c ∈ integerGrid →
    LinearIndependent ℝ ![b - a, c - a] →
    (∀ x ∈ integerGrid, x ∈ convexHull ℝ ({a,b,c} : Set (E 2)) → x ∈ ({a,b,c} : Set (E 2))) →
    euclideanVolume 2 (convexHull ℝ ({a,b,c} : Set (E 2))) = 1 / 2

end A056.GLattice.Spec
