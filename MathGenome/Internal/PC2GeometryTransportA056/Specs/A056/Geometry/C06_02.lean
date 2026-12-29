import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GValuationData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSteiner

open scoped Pointwise
namespace A056.Geometry.C06_02Spec

def hadwiger : Prop :=
  ∀ {n : ℕ} {φ : Set (E n) → ℝ}, IsContinuousInvariantValuation φ →
    ∃! a : Fin (n+1) → ℝ, ∀ K : Set (E n), IsCompact K → Convex ℝ K →
      φ K = ∑ i, a i * intrinsicVolumeSet i.val K

def homogeneous : Prop :=
  ∀ {n : ℕ} {φ : Set (E n) → ℝ}, IsContinuousInvariantValuation φ →
    ∀ {j : ℕ}, j ≤ n →
    (∀ K : Set (E n), IsCompact K → Convex ℝ K → ∀ t : ℝ, 0 < t →
      φ (t • K) = t ^ j * φ K) →
    ∃ c : ℝ, ∀ K : Set (E n), IsCompact K → Convex ℝ K →
      φ K = c * intrinsicVolumeSet j K

end A056.Geometry.C06_02Spec
