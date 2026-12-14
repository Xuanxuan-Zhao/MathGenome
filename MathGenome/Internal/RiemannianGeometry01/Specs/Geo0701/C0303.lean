import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.KillingHopf

set_option autoImplicit false

namespace Geo0701Specs.C0303

open SmoothManifolds.AtlasData P202.MetricData P202.ConnectionData
  P202.LeviCivitaData P202.CurvatureData P202.ConstantCurvaturePolarData
  P202.CompletenessData P202.KillingHopfData

universe u

/-- Killing–Hopf classification for complete connected (n)-manifolds without
boundary. The model has the Euclidean, round spherical, or hyperboloid metric
at the scale fixed by the sectional curvature. The classification includes
the canonical Riemannian universal cover, the simply connected case, and
the smooth Riemannian orbit quotient by the deck group. -/
def killingHopfType : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (M : Type u) [TopologicalSpace M] [ConnectedSpace M]
    (T : SmoothManifold n .euclidean M) (h : RiemannianMetric T)
    (D : Connection (tangentBundle T)), IsLeviCivita h D →
    ∀ R : CurvatureTensor T, RepresentsCurvature D R →
    ∀ k : ℝ, ConstantSectional h R k → LengthMetricComplete h →
    ∃ (X : Type u) (_t : TopologicalSpace X)
      (S : SmoothManifold n .euclidean X) (g : RiemannianMetric S),
      SimplyConnectedSpace X ∧ IsStandardModel S g k ∧
      ∃ f : X → M, Classification S T g h f

end Geo0701Specs.C0303
