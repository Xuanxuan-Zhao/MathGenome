import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.C0514
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.OneFormWeitzenbock
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.ScalarBochner

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Geo0702.C0514

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.ScalarData
open P202.Geometry.ConnectionForms (pointDerivative_global section_ext)
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)
open Specs.Geo0702.Curvature.C0514
open Specs.Geo0702.Curvature.FormData

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private theorem hessian_eval (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (hL : IsLeviCivita g L)
    (f : GlobalSmooth S) (p : M) (v w : TangentSpace S p) :
    hessian g L f p v w =
      pointDerivative (dualConnectionValue L) (differentialValue f).val p v w := by
  let X := fieldLift (S := S) p v
  let Y := fieldLift (S := S) p w
  have h := Geo0702.FormData.hessian_covariant g L hL f X Y p
  rw [← pointDerivative_global (cotangentBundle S) (dualConnectionValue L)
    (differentialValue f) p X] at h
  dsimp only [X, Y] at h
  simpa only [fieldLift_value] using h

private theorem cotangentPairing_differentials (g : RiemannianMetric S) (p : M)
    (f h : GlobalSmooth S) :
    cotangentPairing g p ((differentialValue f).val p) ((differentialValue h).val p) =
      pairing g p ((gradient g f).val p) ((gradient g h).val p) := rfl

/-- The one-form Weitzenböck formula and scalar Bochner identity for the same
Riemannian metric, Levi–Civita connection and curvature. -/
theorem identities : Identities.{u} := by
  intro n a M _ S hS g L hL R hR
  constructor
  · intro α
    refine ⟨Geo0702.FormData.toCovector α, fun _ => rfl, ?_⟩
    intro p
    obtain ⟨s, hs, hp⟩ := Geo0702.OneFormWeitzenbock.formula g L hL R hR α p
    have heq : s = Geo0702.FormData.toCovector α :=
      section_ext (fun x => congrFun hs x)
    simpa only [heq] using hp
  · intro f
    obtain ⟨q, D, hq, hD, h⟩ := Geo0702.scalar_bochner hS g L hL R hR f
    refine ⟨q, D, hq, hD, ?_⟩
    intro p e he
    obtain ⟨hp, hnorm⟩ := h p
    rw [hnorm e he] at hp
    simpa only [hessian_eval g L hL f p, cotangentPairing_differentials] using hp

end Geo0702.C0514
