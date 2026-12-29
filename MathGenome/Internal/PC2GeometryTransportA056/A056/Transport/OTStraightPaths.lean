import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTStraightPaths
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

open MeasureTheory
open scoped unitInterval
namespace A056.Transport
open A056.OT

theorem eval_eq_interpolatePoint {d : ℕ} (γ : Geo (E d)) (t : I) :
    Geo.eval t γ = interpolatePoint t (Geo.endpoints γ) := by
  change γ.val t = (1 - (t : ℝ)) • γ.val 0 + (t : ℝ) • γ.val 1
  rw [← AffineMap.lineMap_apply_module]
  apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
  · simpa only [show ((0 : I) : ℝ) = 0 from rfl, zero_sub, abs_neg, abs_of_nonneg t.property.1]
      using γ.property 0 t
  · simpa only [show ((1 : I) : ℝ) = 1 from rfl, abs_sub_comm (t : ℝ) 1,
      abs_of_nonneg (sub_nonneg.mpr t.property.2)] using γ.property t 1

theorem straightPaths : StraightSpec.straightPaths := by
  intro d x y
  let f : C(I, E d) :=
    ⟨fun t => AffineMap.lineMap x y (t : ℝ),
      (lipschitzWith_lineMap x y (𝕜 := ℝ)).continuous.comp continuous_subtype_val⟩
  have h0 : f 0 = x := AffineMap.lineMap_apply_zero _ _
  have h1 : f 1 = y := AffineMap.lineMap_apply_one _ _
  have hf : IsGeo f := by
    intro s t
    rw [h0, h1]
    exact (dist_lineMap_lineMap x y (s : ℝ) (t : ℝ)).trans (by rw [Real.dist_eq])
  let γ : Geo (E d) := ⟨f, hf⟩
  have he : Geo.endpoints γ = (x, y) := Prod.ext h0 h1
  refine ⟨γ, he, fun t => AffineMap.lineMap_apply_module x y (t : ℝ), ?_⟩
  intro η hη
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  change Geo.eval t η = Geo.eval t γ
  rw [eval_eq_interpolatePoint, eval_eq_interpolatePoint, hη, he]

theorem straightMarginal : StraightSpec.straightMarginal := by
  intro d _ _ P t
  have ev (s : I) : Continuous (Geo.eval (X := E d) s) :=
    (continuous_eval_const s : Continuous (fun f : C(I, E d) => f s)).comp
      continuous_subtype_val
  have he : Measurable (Geo.endpoints (X := E d)) :=
    ((ev 0).prodMk (ev 1)).measurable
  have hz : Measurable (interpolatePoint (d := d) t) := by
    unfold interpolatePoint
    apply Continuous.measurable
    fun_prop
  apply Subtype.ext
  change P.toMeasure.map (Geo.eval t) =
    (P.toMeasure.map Geo.endpoints).map (interpolatePoint t)
  rw [Measure.map_map hz he]
  exact congrArg (fun f => P.toMeasure.map f)
    (funext fun γ => eval_eq_interpolatePoint γ t)

end A056.Transport
