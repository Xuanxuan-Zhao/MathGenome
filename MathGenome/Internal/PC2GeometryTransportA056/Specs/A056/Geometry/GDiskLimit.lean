import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GKinematicValuation

open Filter Topology
open scoped Pointwise
namespace A056.Geometry.GDiskLimitSpec

def disk_limit : Prop :=
  ∀ {n k j : ℕ}, j ≤ k → k ≤ n → ∀ (V : G n k) (K : Set (E n)),
    IsCompact K → Convex ℝ K →
    Tendsto (fun r : ℝ =>
      kinematicIntegral j K (r • ((planeSubspace V).subtype '' (unitBody (planeSubspace V) : Set (planeSubspace V)))) /
        ((κ k).toReal * r ^ k)) atTop
      (𝓝 (affineIntegral V (fun P => intrinsicVolumeSet j (K ∩ P))))

end A056.Geometry.GDiskLimitSpec
