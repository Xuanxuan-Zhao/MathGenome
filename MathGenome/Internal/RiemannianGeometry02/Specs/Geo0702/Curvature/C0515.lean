import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.OneFormWeitzenbock

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Curvature.C0515

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
open P202.RicciData (ricci)
open Specs.Geo0702.Curvature.FormData
open Specs.Geo0702.Curvature.OneFormWeitzenbock (covectorValue)

universe u

/-- A harmonic one-form on a closed manifold of nonnegative Ricci curvature
is parallel, and vanishes on every component with a point of positive Ricci curvature. -/
def BochnerVanishing : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (hL : IsLeviCivita g L)
    (R : CurvatureTensor S), RepresentsCurvature L R →
    _root_.Geo0702.IsClosedManifold S →
    (∀ (p : M) (v : TangentSpace S p), 0 ≤ ricci R p v v) →
    ∀ α : FormValue S 1, (∀ p, (hodgeLaplacianValue g L hL 1 α).val p = 0) →
      (∃ s : CovectorSection S, s.val = (fun p => covectorValue p (α.val p)) ∧
        _root_.Geo0702.BundleData.IsParallelSection (dualConnectionValue L) s) ∧
      (∀ p : M, (∀ v : TangentSpace S p, v ≠ 0 → 0 < ricci R p v v) →
        ∀ q ∈ connectedComponent p, α.val q = 0)

end Specs.Geo0702.Curvature.C0515
