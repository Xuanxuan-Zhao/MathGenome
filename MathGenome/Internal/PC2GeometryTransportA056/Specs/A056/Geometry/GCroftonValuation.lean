import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFiberConvergence
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GIntersectionMeasurable
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GValuationData

open scoped Pointwise
namespace A056.Geometry.GCroftonValuationSpec

def crofton_valuation : Prop :=
  ∀ {n k j : ℕ}, j ≤ k → k ≤ n → ∀ V : G n k,
    let φ := fun K : Set (E n) =>
      affineIntegral V (fun F => intrinsicVolumeSet j (K ∩ F))
    IsContinuousInvariantValuation φ ∧
      ∀ K : Set (E n), IsCompact K → Convex ℝ K →
        ∀ c : ℝ, 0 ≤ c → φ (c • K) = c ^ (n - k + j) * φ K

end A056.Geometry.GCroftonValuationSpec
