import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.BochnerTrace
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RicciScalarBianchi
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.BochnerTrace

open SmoothManifolds.TangentData SmoothManifolds.SectionExtensionData
open P202.ConnectionData P202.CurvatureData P202.RicciData P202.ScalarData
open P202.Geometry

universe u

theorem divergence_acceleration : Specs.Geo0701.BochnerTrace.divergence_accelerationType.{u} := by
  intro n a M _ S _ g C hC R hR X p
  dsimp only
  let A := fun q => pointDerivative C X.val q
  let B := fun q => pointDerivative C (C.cov X X).val q
  let Q := fun q =>
    RicciScalarBianchi.curvatureEndomorphism (R.val q) (X.val q) (X.val q)
  let K := fun q => B q - (A q).comp (A q) - Q q
  have hAeval (Y : Field S) (q : M) : A q (Y.val q) = (C.cov Y X).val q :=
    ConnectionForms.pointDerivative_global _ C X q Y
  have hA (Y : Field S) :
      SmoothSection (tangentBundle S) (fun q => A q (Y.val q)) := by
    simp only [hAeval]
    exact (C.cov Y X).property
  -- The curvature commutator and torsion identity identify K with ∇_X A.
  have hK (Y : Field S) (q : M) :
      K q (Y.val q) =
        (C.cov X ⟨fun r => A r (Y.val r), hA Y⟩).val q -
          A q ((C.cov X Y).val q) := by
    have hAY : (⟨fun r => A r (Y.val r), hA Y⟩ : Field S) = C.cov Y X :=
      Subtype.ext (funext (hAeval Y))
    rw [hAY]
    have hb := LeviCivita.bracket_eq_cov_sub TorsionAndMetric.torsion_apply C hC.1 Y X q
    have hbracket :
        (C.cov (P202.TorsionMetricData.bracket Y X) X).val q =
          A q ((C.cov Y X).val q) - A q ((C.cov X Y).val q) := by
      rw [← hAeval, hb]
      exact map_sub (A q) _ _
    have hQ : Q q (Y.val q) = (curvature C Y X X).val q := hR Y X X q
    have hB : B q (Y.val q) = (C.cov Y (C.cov X X)).val q :=
      ConnectionForms.pointDerivative_global _ C (C.cov X X) q Y
    simp only [K, LinearMap.sub_apply, LinearMap.comp_apply, hAeval Y, hB, hQ,
      curvature, ConnectionForms.section_add_apply, ConnectionForms.section_smul_apply,
      hbracket, neg_one_smul]
    abel
  have htrace := RicciScalarBianchi.trace_derivative C X A hA K hK p
  have hRic :
      LinearMap.trace ℝ (TangentSpace S p) (Q p) = ricci R p (X.val p) (X.val p) := by
    rfl
  change LinearMap.trace ℝ (TangentSpace S p) (B p) =
    LinearMap.trace ℝ (TangentSpace S p) ((A p).comp (A p)) +
      scalarDerivative S (fun q => LinearMap.trace ℝ (TangentSpace S q) (A q))
        p (X.val p) + ricci R p (X.val p) (X.val p)
  rw [htrace, ← hRic]
  let tr := LinearMap.trace ℝ (TangentSpace S p)
  change tr (B p) = tr ((A p).comp (A p)) + tr (B p - (A p).comp (A p) - Q p) + tr (Q p)
  rw [map_sub tr (B p - (A p).comp (A p)) (Q p), map_sub tr (B p) ((A p).comp (A p))]
  abel

end Geo0701.BochnerTrace
