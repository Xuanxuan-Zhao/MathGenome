import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GKinematicValuation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C06_02

namespace A056.Geometry.GKinematicExpansionSpec

def coefficientValuations : Prop :=
  ∀ {n j : ℕ}, j ≤ n →
    ∃ b : Fin (n+1) → Set (E n) → ℝ,
      (∀ k, IsContinuousInvariantValuation (b k)) ∧
      ∀ K L : Set (E n), IsCompact K → Convex ℝ K → IsCompact L → Convex ℝ L →
        kinematicIntegral j K L = ∑ k, b k K * intrinsicVolumeSet k.val L

def expansion : Prop :=
  ∀ {n j : ℕ}, j ≤ n →
    ∃ a : ℕ → ℝ, ∀ K L : Set (E n), IsCompact K → Convex ℝ K →
      IsCompact L → Convex ℝ L →
      kinematicIntegral j K L = ∑ k ∈ Finset.Icc j n,
        a k * intrinsicVolumeSet (n-k+j) K * intrinsicVolumeSet k L

end A056.Geometry.GKinematicExpansionSpec
