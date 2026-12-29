import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData

open Filter MeasureTheory
open scoped Topology Pointwise

namespace A056.Geometry.GGridVolumeSpec

/-- The grid limit needs no integrality of the vertices. -/
def gridVolume : Prop :=
  ∀ {d : ℕ} {Q : Set (E d)}, Q.Nonempty → IsPolytope Q → affineSpan ℝ Q = ⊤ →
    Tendsto (fun k : ℕ => (Nat.card (((k : ℝ) • Q) ∩ GLattice.integerGrid : Set (E d)) : ℝ) / (k : ℝ) ^ d)
      atTop (𝓝 (volume.real Q)) ∧ 0 < volume.real Q

end A056.Geometry.GGridVolumeSpec
