import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakLaplacian

namespace Geo0701.WeakStrictMinimumSpec

open Set TopologicalSpace
open SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData P202.MetricData
open Geo0701.WeakLaplacianSpec

universe u

/-- The zero set of a nonnegative locally Lipschitz distributional supersolution
is open. On a preconnected open domain an interior zero forces vanishing throughout. -/
def Statement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    [PreconnectedSpace M] (g : RiemannianMetric S) (U : Opens M) (f : M → ℝ),
    locallyLipschitz g U f → weakLaplacianLE g U f 0 → (∀ x ∈ U, 0 ≤ f x) →
    IsOpen {x ∈ (U : Set M) | f x = 0} ∧
      (IsPreconnected (U : Set M) → ∀ z ∈ U, f z = 0 → ∀ x ∈ U, f x = 0)

end Geo0701.WeakStrictMinimumSpec
