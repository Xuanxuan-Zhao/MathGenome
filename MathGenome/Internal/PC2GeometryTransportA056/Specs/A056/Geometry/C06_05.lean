import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GKinematicValuation

namespace A056.Geometry.C06_05Spec

def principalKinematic : Prop :=
  ∀ {n j : ℕ}, j ≤ n → ∀ K L : Set (E n),
    IsCompact K → Convex ℝ K → IsCompact L → Convex ℝ L →
    kinematicIntegral j K L = ∑ k ∈ Finset.Icc j n,
      ((k.choose j : ℝ) * (κ k).toReal * (κ (n-k+j)).toReal /
        ((n.choose (k-j) : ℝ) * (κ n).toReal * (κ j).toReal)) *
      intrinsicVolumeSet (n-k+j) K * intrinsicVolumeSet k L

end A056.Geometry.C06_05Spec
