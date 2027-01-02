import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FlagComparison

namespace IndexGeometry.TOP08.BoundaryPush
open Structures DualCells

def avoidStatement : Prop :=
  ∀ (M : PLManifold) [CompactSpace M] (x : M), x ∈ bd M →
    ∀ U : Set M, IsOpen U → x ∈ U →
    ∃ H : C(unitInterval × M, M), (∀ z, H (0,z) = z) ∧
      (∀ t z, z ∉ U → H (t,z) = z) ∧ ∀ z, H (1,z) ≠ x

def expandStatement : Prop :=
  ∀ (M : PLManifold) [CompactSpace M] (x : M), x ∈ bd M →
    ∀ U : Set M, IsOpen U → x ∈ U →
    ∃ y ∈ U, y ∉ bd M ∧ ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧
      ∀ T : Set M, IsCompact T → y ∉ T →
      ∃ G : C(unitInterval × M, M), (∀ z, G (0,z) = z) ∧
        (∀ t z, z ∉ U → G (t,z) = z) ∧ (∀ t z, z ∈ bd M → G (t,z) = z) ∧
        ∀ z ∈ T, G (1,z) ∉ N ∨ G (1,z) ∈ bd M

end IndexGeometry.TOP08.BoundaryPush
