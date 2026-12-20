import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.ScalarBochner
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ParallelGradient
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702

open SmoothManifolds.TangentData
open P202.ConnectionData P202.ScalarData P202.MetricData P202.RicciData
open P202.Geometry

open private trace_square_hessian from
  MathGenome.Internal.RiemannianGeometry01.Geo0701.ParallelGradient

universe u

/-- The scalar Bochner identity with the divergence-of-gradient sign. -/
theorem scalar_bochner : Specs.Geo0702.Curvature.ScalarBochner.Identity.{u} := by
  intro n a M _ S hS g C hC R hR b
  let X := gradient g b
  obtain ⟨f, hf, hBochner⟩ := Geo0701.ParallelGradient.bochner_identity hS g C hC R hR b
  let L : GlobalSmooth S :=
    ⟨laplacian g C b, (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr
      (fun p => (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
        (GreenDivergenceCore.divergence_smooth C X p))⟩
  refine ⟨f, L, hf, fun _ => rfl, ?_⟩
  intro p
  let A := pointDerivative C X.val p
  have hnorm (e : Module.Basis (Fin n) ℝ (TangentSpace S p))
      (he : IsOrthonormalBasis g p e) :
      LinearMap.trace ℝ (TangentSpace S p) (A.comp A) =
        ∑ i, ∑ j, (hessian g C b p (e i) (e j)) ^ 2 :=
    trace_square_hessian g C hC b p e he
  refine ⟨?_, hnorm⟩
  obtain ⟨e, he⟩ := RicciScalarBianchi.exists_orthonormal_basis g p
  have hpair : pairing g p (X.val p) ((gradient g L).val p) =
      scalarDerivative S (laplacian g C b) p (X.val p) :=
    (g.symmetric p (X.val p) ((gradient g L).val p)).trans
      (ScalarCalculus.gradient_pairing g L p (X.val p))
  change laplacian g C f p / 2 =
    LinearMap.trace ℝ (TangentSpace S p) (A.comp A) +
      pairing g p (X.val p) ((gradient g L).val p) + ricci R p (X.val p) (X.val p)
  rw [hnorm e he, hpair]
  exact hBochner p e he

end Geo0702
