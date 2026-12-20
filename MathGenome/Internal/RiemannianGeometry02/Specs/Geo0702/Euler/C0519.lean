import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalForm
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DeRhamBridge
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.EulerPoincare

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Specs.Geo0702.Euler.C0519

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.OrientationData
open P202.ConnectionData P202.MetricData
open P202Specs.EulerPoincare (HomologyFiniteType topologicalEuler)
open _root_.Geo0702.FrameData (BundleOrientation)
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue)
open Specs.Geo0702.Euler.DiagonalForm (MatchesOrientation)
open Specs.Geo0702.Euler.DeRhamBridge (calculus)
open Specs.Geo0702.Euler.ExteriorCalculus (integrateValue smoothFormValue)
open Specs.Geo0702.Euler.PfaffianAlgebra (IsEulerForm)

universe u

/-- The chosen Levi–Civita connection preserves the Riemannian fibre pairing. -/
theorem leviCivita_metricCompatible {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) :
    _root_.Geo0702.BundleData.IsMetricCompatible (leviCivitaConnectionValue g) g.form :=
  (Classical.choose_spec (Geo0701.C0103.exists_unique g).exists).2

/-- Closed support is compact on a closed manifold. -/
theorem compact_form_support {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (hClosed : _root_.Geo0702.IsClosedManifold S)
    (ω : smoothFormValue S k) : IsCompact (sectionSupport ω.val) :=
  hClosed.1.of_isClosed_subset isClosed_closure (Set.subset_univ _)

/-- C05.19. The global normalized curvature Pfaffian of the oriented
Levi–Civita connection integrates to the rational singular Euler
characteristic. The local formulas are in every positive orthonormal frame. -/
def chernGaussBonnetType : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (2*m) .euclidean M}
    (hm : 0 < m) (g : RiemannianMetric S) (o : Orientation S)
    (hClosed : _root_.Geo0702.IsClosedManifold S),
    ∃ hQ : HomologyFiniteType ℚ M,
      (∃ b : BundleOrientation (tangentBundle S), MatchesOrientation o b) ∧
      ∀ (b : BundleOrientation (tangentBundle S)), MatchesOrientation o b →
        let IsPfaffian (ω : (calculus S).closed (2*m)) :=
          IsEulerForm hm g b (leviCivitaConnectionValue g) (leviCivita_metricCompatible g) ω.val
        (∃ ω, IsPfaffian ω) ∧
        ∀ ω, IsPfaffian ω →
          integrateValue o ω.val (compact_form_support hClosed ω.val) = (topologicalEuler M hQ : ℝ)

end Specs.Geo0702.Euler.C0519
