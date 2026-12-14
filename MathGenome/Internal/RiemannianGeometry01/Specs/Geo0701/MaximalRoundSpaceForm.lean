import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0303
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelRadius

set_option autoImplicit false

namespace Geo0701.Specs.MaximalRoundSpaceForm

open SmoothManifolds.AtlasData P202.MetricData P202.ConnectionData
  P202.LeviCivitaData P202.CurvatureData P202.ConstantCurvaturePolarData
  P202.CompletenessData P202.CompleteExponentialData P202.KillingHopfData P202.SpaceFormData

universe u

/-- The constant-curvature step of maximal diameter rigidity. A pair at the
positive comparison radius forces a global isometry to the induced round
sphere, with a complete simply connected spherical realization. -/
def maximalRoundSpaceFormType : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (M : Type u) [TopologicalSpace M] [ConnectedSpace M]
    (T : SmoothManifold n .euclidean M) (h : RiemannianMetric T)
    (D : Connection (tangentBundle T)), IsLeviCivita h D →
    ∀ R : CurvatureTensor T, RepresentsCurvature D R →
    ∀ (k : ℝ), 0 < k → ConstantSectional h R k → LengthMetricComplete h →
    ∀ p q : M, lengthDistance h p q = Real.pi / Real.sqrt k →
    ∃ (A : EuclideanModel (n + 1)) (B : SphericalModel n (1 / Real.sqrt k) A),
      B.Conclusion ∧ Nonempty (CrossIsometry T B.manifold h B.metric)

end Geo0701.Specs.MaximalRoundSpaceForm
