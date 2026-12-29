import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GVoronoi

open Real
namespace A056.Geometry.C05_07Spec
open GLattice

def optimal : Prop :=
  ∀ (B : E 2 ≃ₗ[ℝ] E 2) (r : ℝ), 0 ≤ r → ballCovering (lattice B) r →
    ENNReal.ofReal (2 * π / (3 * √3)) ≤ spatialMean B r ∧
    (spatialMean B r = ENNReal.ofReal (2 * π / (3 * √3)) ↔
      ∃ a : ℝ, isTriangular (lattice B) a ∧ r = a / √3)

def attain : Prop :=
  ∀ (B : E 2 ≃ₗ[ℝ] E 2) (a : ℝ), isTriangular (lattice B) a →
    ballCovering (lattice B) (a / √3) ∧
    spatialMean B (a / √3) = ENNReal.ofReal (2 * π / (3 * √3))

end A056.Geometry.C05_07Spec
