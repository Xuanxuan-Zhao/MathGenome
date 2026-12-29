import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TiltData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiableVarifoldData

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace A056
namespace TiltData
open TiltDataSpec

abbrev projectionGapSq : projectionGapSqType := @A056.projectionGapSq
abbrev planeDisk : planeDiskType := @A056.planeDisk
abbrev relativeSupport : relativeSupportType := @Varifold.relativeSupport
abbrev curvatureBound : curvatureBoundType := @Varifold.curvatureBound
abbrev HasBoundedMeanCurvature : HasBoundedMeanCurvatureType := @Varifold.HasBoundedMeanCurvature
abbrev tilt : tiltType := @Varifold.tilt
abbrev UnitScale : UnitScaleType := @Varifold.UnitScale

end TiltData

variable {N m : ℕ} {U : Set (E N)}

theorem continuous_projectionGapSq (P : G N m) :
    Continuous (fun S : G N m => projectionGapSq S P) := by
  unfold projectionGapSq
  fun_prop

theorem Varifold.Represents.tilt_eq_tangent {V : Varifold U m} {M : Set (E N)}
    {θ : U → ℝ} {T : E N → G N m} (h : V.Represents M θ T)
    (P : G N m) (a : E N) (r : ℝ) :
    V.tilt P a r =
      (∫⁻ x in {x : U | x.val ∈ Metric.ball a r},
        ENNReal.ofReal (projectionGapSq (T x.val) P) ∂V.weight) / ENNReal.ofReal r ^ m := by
  have hs : MeasurableSet {z : GrassmannBundle U m | z.1.val ∈ Metric.ball a r} :=
    (measurable_subtype_coe.comp measurable_fst) measurableSet_ball
  have hf : Measurable (fun z : GrassmannBundle U m =>
      ENNReal.ofReal (projectionGapSq z.2 P)) :=
    ((continuous_projectionGapSq P).measurable.comp measurable_snd).ennreal_ofReal
  rw [Varifold.tilt, h.weight_eq, h.2, tangentGraphMeasure,
    Measure.restrict_map_of_aemeasurable h.1.graph_aemeasurable hs,
    lintegral_map' hf.aemeasurable h.1.graph_aemeasurable.restrict]
  <;> rfl

end A056
