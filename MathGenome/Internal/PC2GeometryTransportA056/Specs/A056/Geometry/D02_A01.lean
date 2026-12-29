import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GUnconditionalLogs
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEllipsoids

open MeasureTheory
namespace A056.Geometry
open LogBody

def unconditionalPolarVolumeSpec : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ C : Set (E n), IsCompact C → Convex ℝ C →
    (interior C).Nonempty →
    (∀ i : Fin n, ∀ x ∈ C, flipSigns (fun j => decide (j = i)) x ∈ C) →
    volume C * volume (diamondPolar C) ≤ κ n ^ 2 ∧
      (volume C * volume (diamondPolar C) = κ n ^ 2 → IsCenteredEllipsoid C)

end A056.Geometry
