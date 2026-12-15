import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KGlobalJoins
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KPatchwork
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSimplyConnected

/-! Global CAT(0) comparison in the simply connected case. -/

set_option autoImplicit false

open unitInterval

namespace Geo05.KSimplyConnected

universe u

/-- Metric Cartan–Hadamard for simply connected complete length spaces. -/
theorem cat_of_locallyCATZero : SimplyConnectedSpec.cat_of_locallyCATZero.{u} := by
  intro X _ _ _ hLength hLocal
  choose F hF using KGlobalJoins.existsContinuousSegments hLength hLocal
  choose join hJoin using fun a b => (hF a b).1
  have hUnique (a b : X) :
      Nonempty (GeodesicSegment a b) ∧ Subsingleton (GeodesicSegment a b) := by
    refine ⟨⟨join a b⟩, ⟨fun p q => ?_⟩⟩
    apply Subtype.ext
    apply Path.ext
    exact congrArg (fun f : C(I, X) => (f : I → X))
      (((hF a b).2 p).trans ((hF a b).2 q).symm)
  have hBalls (x : X) : ∃ r : ℝ, 0 < r ∧ GeodesicConvex (Metric.ball x r) ∧
      CAT 0 (Metric.ball x r) := by
    obtain ⟨R, hR, hBall⟩ :=
      hasConvexCATZeroBalls_of_locallyCATZero hLength hLocal x
    obtain ⟨hCat, hConvex⟩ := hBall (R / 2) (half_pos hR) (half_lt_self hR)
    exact ⟨R / 2, half_pos hR, hConvex, hCat⟩
  refine ⟨fun a b _ => (hUnique a b).1, fun T _ => ?_⟩
  let radial (s : I) := join (T.v 0) ((T.side 1).val s)
  apply KPatchwork.upperComparison_of_continuous_radial hUnique hBalls T radial
  have hFamily : Continuous (fun s : I => F (T.v 0) ((T.side 1).val s)) :=
    (F (T.v 0)).continuous.comp (T.side 1).val.continuous
  have hEval : Continuous (fun st : I × I => F (T.v 0) ((T.side 1).val st.1) st.2) :=
    continuous_eval.comp ((hFamily.comp continuous_fst).prodMk continuous_snd)
  convert hEval using 1
  ext st
  exact congrArg (fun f : C(I, X) => f st.2) (hJoin (T.v 0) ((T.side 1).val st.1))

end Geo05.KSimplyConnected
