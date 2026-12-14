import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ScalarCalculus
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.RegularLevels

set_option autoImplicit false

namespace Specs.Geo0701.GradientLevel

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MapClassData SmoothManifolds.BoundaryData
open P202.MetricData P202.ScalarData P202.ConnectionData

universe u

/-- The zero level has the subspace topology and the metric induced by its
inclusion. The intrinsic scalar differential identifies its tangent image. -/
def zeroLevelType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (b : GlobalSmooth S), 2 ≤ n →
    (∀ p, tangentNorm g p ((gradient g b).val p) = 1) →
    (∃ p, b.val p = 0) →
    let N := b.val ⁻¹' ({0} : Set ℝ)
    ∃ (R : SmoothManifold (n - 1) .euclidean N)
      (hι : IsSmoothEmbedding R S Subtype.val) (k : RiemannianMetric R),
      intrinsicBoundary R = ∅ ∧
      (∀ (p : N) (v w : TangentSpace R p),
        pairing k p v w = pairing g p.val
          (SmoothManifolds.differential R S Subtype.val hι.1 p v)
          (SmoothManifolds.differential R S Subtype.val hι.1 p w)) ∧
      ∀ p : N,
        LinearMap.range (SmoothManifolds.differential R S Subtype.val hι.1 p) =
          LinearMap.ker (scalarDerivative S b.val p.val) ∧
        ∀ v : TangentSpace S p.val,
          v ∈ LinearMap.ker (scalarDerivative S b.val p.val) ↔
            pairing g p.val ((gradient g b).val p.val) v = 0

end Specs.Geo0701.GradientLevel
