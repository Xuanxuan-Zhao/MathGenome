import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GIntersectionMeasurable
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GValuationData

noncomputable section
open MeasureTheory
open scoped Pointwise
namespace A056.Geometry

def kinematicIntegral {n : ℕ} (j : ℕ) (K L : Set (E n)) : ℝ :=
  ∫ g : SO n, ∫ x : E n,
    intrinsicVolumeSet j (K ∩ (fun y => g.val y + x) '' L)
      ∂euclideanVolume n ∂rotationHaar n

namespace GKinematicValuationSpec

def symmetry : Prop :=
  ∀ {n j : ℕ}, j ≤ n → ∀ K L : Set (E n), IsCompact K → Convex ℝ K →
    IsCompact L → Convex ℝ L → kinematicIntegral j K L = kinematicIntegral j L K

def valuations : Prop :=
  ∀ {n j : ℕ}, j ≤ n → ∀ L : Set (E n), IsCompact L → Convex ℝ L →
    IsContinuousInvariantValuation (fun K => kinematicIntegral j K L) ∧
    IsContinuousInvariantValuation (kinematicIntegral j L)

def scaling : Prop :=
  ∀ {n j : ℕ}, j ≤ n → ∀ K L : Set (E n), IsCompact K → Convex ℝ K →
    IsCompact L → Convex ℝ L → ∀ c : ℝ, 0 ≤ c →
      kinematicIntegral j (c • K) (c • L) = c^(n+j) * kinematicIntegral j K L

end GKinematicValuationSpec
end A056.Geometry
