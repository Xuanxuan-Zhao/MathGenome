import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C05_05

namespace A056.Geometry.C05_06Spec
open GLattice

def optimal : Prop := ∀ (B : E 2 ≃ₗ[ℝ] E 2) (r : ℝ), 0 ≤ r →
  ballPacking (lattice B) r →
  spatialMean B r ≤ ENNReal.ofReal (Real.pi / (2 * Real.sqrt 3)) ∧
  (spatialMean B r = ENNReal.ofReal (Real.pi / (2 * Real.sqrt 3)) ↔
    isTriangular (lattice B) (2 * r))

def attainment : Prop := ∀ (B : E 2 ≃ₗ[ℝ] E 2) (a : ℝ),
  isTriangular (lattice B) a →
  ballPacking (lattice B) (a / 2) ∧
  spatialMean B (a / 2) = ENNReal.ofReal (Real.pi / (2 * Real.sqrt 3))

end A056.Geometry.C05_06Spec
