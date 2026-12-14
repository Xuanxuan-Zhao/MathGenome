import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RealProduct

set_option autoImplicit false

namespace Geo0701Specs.RealProductExists

open SmoothManifolds.AtlasData P202.MetricData

universe u

/-- Every smooth boundaryless Riemannian manifold admits the Riemannian
product with the standard real line. -/
def exists_real_productType : Prop :=
  ∀ {m : ℕ} {N : Type u} [TopologicalSpace N]
    (S : SmoothManifold m .euclidean N) (g : RiemannianMetric S),
    ∃ (P : SmoothManifold (1 + m) .euclidean (ℝ × N)) (h : RiemannianMetric P),
      RealProduct.realProductValue S g P h

end Geo0701Specs.RealProductExists
