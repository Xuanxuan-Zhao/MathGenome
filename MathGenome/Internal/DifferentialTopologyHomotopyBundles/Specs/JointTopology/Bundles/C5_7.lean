import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.C0519

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace JointTopology.Bundles.GaussBonnet
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.OrientationData
open P202.ConnectionData P202.MetricData
open P202Specs.EulerPoincare (HomologyFiniteType topologicalEuler)
open Geo0702.FrameData (BundleOrientation)
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue)
open Specs.Geo0702.Euler.DiagonalForm (MatchesOrientation)
open Specs.Geo0702.Euler.DeRhamBridge (calculus)
open Specs.Geo0702.Euler.ExteriorCalculus (integrateValue)
open Specs.Geo0702.Euler.PfaffianAlgebra (IsEulerForm)
open Specs.Geo0702.Euler.C0519 (leviCivita_metricCompatible compact_form_support)
universe u

/-- TOP06-5.7. With the orientation on the tangent bundle induced by
the given manifold orientation, the closed form represented in positive
orthonormal frames by the normalized curvature Pfaffian exists, and its
integral is the rational singular Euler characteristic. -/
def integralType : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (2*m) .euclidean M}
    (hm : 0 < m) (g : RiemannianMetric S) (o : Orientation S)
    (hc : Geo0702.IsClosedManifold S),
    ∃ hQ : HomologyFiniteType ℚ M,
      (∃ b : BundleOrientation (tangentBundle S), MatchesOrientation o b) ∧
      ∀ (b : BundleOrientation (tangentBundle S)), MatchesOrientation o b →
        let pf (ω : (calculus S).closed (2*m)) :=
          IsEulerForm hm g b (leviCivitaConnectionValue g) (leviCivita_metricCompatible g) ω.val
        (∃ ω, pf ω) ∧
        ∀ ω, pf ω →
          integrateValue o ω.val (compact_form_support hc ω.val) = (topologicalEuler M hQ : ℝ)

end JointTopology.Bundles.GaussBonnet
