import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.FormAdjoint

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Curvature.OneFormWeitzenbock

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
open Specs.Geo0702.Curvature.FormData

universe u

/-- Linear evaluation identifies the exterior one-form fiber with the cotangent fiber. -/
def covectorValue {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (p : M) (ω : Fiber (S := S) p 1) :
    Module.Dual ℝ (TangentSpace S p) :=
  (AlternatingMap.ofSubsingleton ℝ (TangentSpace S p) ℝ (0 : Fin 1)).symm
    (evaluationEquiv p 1 ω)

/-- The Weitzenböck formula on smooth one-forms for the nonnegative Hodge
and rough Laplacians, with curvature of the same Levi–Civita connection. -/
def OneFormWeitzenbock : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (hL : IsLeviCivita g L)
    (R : CurvatureTensor S), RepresentsCurvature L R →
    ∀ (α : FormValue S 1) (p : M),
      ∃ s : CovectorSection S, s.val = (fun q => covectorValue q (α.val q)) ∧
        covectorValue p ((hodgeLaplacianValue g L hL 1 α).val p) =
          roughOneFormValue g L s p + ricciActionValue g R p (s.val p)

end Specs.Geo0702.Curvature.OneFormWeitzenbock
