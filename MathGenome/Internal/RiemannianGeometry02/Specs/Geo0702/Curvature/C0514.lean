import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.OneFormWeitzenbock
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.ScalarBochner

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Curvature.C0514

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
  P202.RicciData P202.ScalarData
open Specs.Geo0702.Curvature.FormData
open Specs.Geo0702.Curvature.OneFormWeitzenbock (covectorValue)

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- The pairing on cotangent fibers induced by the inverse Riemannian metric. -/
def cotangentPairing (g : RiemannianMetric S) (p : M)
    (α β : Module.Dual ℝ (TangentSpace S p)) : ℝ :=
  pairing g p ((musical g p).symm α) ((musical g p).symm β)

/-- C05.14 on a boundaryless Riemannian manifold. The scalar identity writes
the squared norm of the dual covariant derivative in any orthonormal basis. -/
def Identities : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}, intrinsicBoundary S = ∅ →
    ∀ (g : RiemannianMetric S) (L : Connection (tangentBundle S))
      (hL : IsLeviCivita g L) (R : CurvatureTensor S), RepresentsCurvature L R →
      (∀ α : FormValue S 1, ∃ s : CovectorSection S,
        (∀ p, s.val p = covectorValue p (α.val p)) ∧
        ∀ p, covectorValue p ((hodgeLaplacianValue g L hL 1 α).val p) =
          roughOneFormValue g L s p + ricciActionValue g R p (s.val p)) ∧
      (∀ f : GlobalSmooth S, ∃ q D : GlobalSmooth S,
        (∀ p, q.val p = cotangentPairing g p ((differentialValue f).val p)
          ((differentialValue f).val p)) ∧
        (∀ p, D.val p = laplacian g L f p) ∧
        ∀ (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p)),
          IsOrthonormalBasis g p e →
          let df := (differentialValue f).val
          let A := pointDerivative (dualConnectionValue L) df p
          laplacian g L q p / 2 =
            (∑ i, ∑ j, (A (e i) (e j)) ^ 2) +
            cotangentPairing g p (df p) ((differentialValue D).val p) +
            ricci R p ((gradient g f).val p) ((gradient g f).val p))

end Specs.Geo0702.Curvature.C0514
