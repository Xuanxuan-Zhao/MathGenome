import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.Schur

set_option autoImplicit false

namespace Specs.Geo0701.C0212

open _root_.SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData P202.MetricData P202.ConnectionData
  P202.LeviCivitaData P202.CurvatureData P202.SchurData

universe u

/-- C02.12 (Schur's lemma) for a connected Riemannian manifold without boundary.
The prescribed common sectional curvature may be any real-valued function. -/
def schurType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n ModelKind.euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (T : CurvatureTensor S), RepresentsCurvature C T → 3 ≤ n →
    ∀ (k : M → ℝ), PointwiseSectional g T k → ∃ k₀ : ℝ, ∀ p : M, k p = k₀

end Specs.Geo0701.C0212
