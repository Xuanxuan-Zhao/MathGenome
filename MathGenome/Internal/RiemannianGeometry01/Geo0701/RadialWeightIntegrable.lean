import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialWeightIntegrable
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PolarIntegration
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeIntegration

import MathGenome.Internal.RiemannianGeometry01.Geo0701.PolarIntegration
set_option autoImplicit false

noncomputable section

namespace Geo0701.RadialWeightIntegrable

open Set MeasureTheory
open scoped ENNReal Topology
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
open P202.CutTimeData P202.CutPolarData P202.PolarVolumeData
open P202.PolarComparisonData (RicciLowerBound)
open P202.PolarIntegrationData (metricBall)
open Geo0701.ModelFunctions

universe u

private theorem continuous_companion (k : ℝ) : Continuous (companion k) :=
  continuous_iff_continuousAt.mpr fun t =>
    ((P202.Geometry.ConstantCurvaturePolar.scalar_model k).2.2.2.1 t).continuousAt

private theorem weighted_cotangent_bound {n : ℕ} (hn : 2 ≤ n)
    {k t j : ℝ} (ht : t ∈ comparisonInterval k) (hj : 0 ≤ j)
    (hj_le : j ≤ s k t ^ (n - 1)) :
    ‖comparisonCotangent k t * j‖ ≤ |companion k t| * s k t ^ (n - 2) := by
  have hs := ModelIdentities.s_pos ht
  have hpow : s k t ^ (n - 1) = s k t ^ (n - 2) * s k t := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hj, comparisonCotangent, abs_div,
    abs_of_pos hs]
  calc
    _ ≤ |companion k t| / s k t * s k t ^ (n - 1) :=
      mul_le_mul_of_nonneg_left hj_le (div_nonneg (abs_nonneg _) hs.le)
    _ = _ := by rw [hpow]; field_simp

theorem integrableOn_ball_conditional
    (transfer : Specs.Geo0701.PolarIntegration.integrable_iffType.{u})
    (radial : Specs.Geo0701.PolarIntegration.polar_distanceType.{u}) :
    Specs.Geo0701.RadialWeightIntegrable.integrableOn_ballType.{u} := by
  intro n M _ _ S g hn hc C hC R hR k hk F hF p L hL hb
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let := P202.Geometry.PolarVolumeDensity.sphere_finite g p
  let μ := P202.CutNullData.volume g
  let ν := (volume : Measure ℝ).prod (sphereMeasure g p)
  let r := lengthDistance g p
  let B := metricBall g p L
  let f : M → ℝ := B.indicator (fun x => comparisonCotangent k (r x))
  let j := truncatedDensity g F p
  let P := polarMap g F p
  change IntegrableOn (fun x => comparisonCotangent k (r x)) B μ
  have hr : Continuous r :=
    (P202.Geometry.CompleteExponentialMinimizers.lengthDistance_continuous g).comp
      (continuous_const.prodMk continuous_id)
  have hB : MeasurableSet B := (isOpen_lt hr continuous_const).measurableSet
  have hs : Continuous (s k) := (ModelIdentities.contDiff_s k).continuous
  have hf : Measurable f :=
    (((continuous_companion k).measurable.div hs.measurable).comp hr.measurable).indicator hB
  have hP : Measurable P :=
    (P202.Geometry.PolarVolumeIntegration.polarMap_continuous g hc C hC F hF p).measurable
  have hreg := P202.Geometry.PolarVolumeDensity.regularity S g hn hc C hC R hR F hF p
  have hj : Measurable j := hreg.2.2.1
  rw [← integrable_indicator_iff hB]
  change Integrable f μ
  change ENNReal.ofReal L < b k at hb
  apply (transfer S g hn hc C hC R hR F hF p f hf.aestronglyMeasurable).mpr
  let G : ℝ → ℝ := fun t => |companion k t| * |s k t| ^ (n - 2)
  have hG : Continuous G := (continuous_companion k).abs.mul (hs.abs.pow _)
  have hG_int : Integrable ((Icc 0 L).indicator G) (volume : Measure ℝ) :=
    (hG.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  change Integrable (fun tv => f (P tv) * j tv) ν
  refine (hG_int.comp_fst (sphereMeasure g p)).mono'
    (((hf.comp hP).mul hj).aestronglyMeasurable) (ae_of_all _ ?_)
  intro tv
  have hG_nonneg : 0 ≤ (Icc 0 L).indicator G tv.1 :=
    indicator_nonneg (fun t _ => mul_nonneg (abs_nonneg (companion k t))
      (pow_nonneg (abs_nonneg (s k t)) _)) tv.1
  by_cases hd : tv ∈ polarDomain g F p
  · have hdist : r (P tv) = tv.1 := radial S g hn hc C hC F hF p tv hd
    by_cases hlt : tv.1 < L
    · have ht0 : 0 < tv.1 := hd.1
      have ht := (mem_comparisonInterval k tv.1).mpr
        ⟨ht0, (ENNReal.ofReal_le_ofReal hlt.le).trans_lt hb⟩
      have hj_le : j tv ≤ s k tv.1 ^ (n - 1) := by
        have hratio :=
          (P202.Geometry.PolarDensityComparison.truncated_comparison
            S g hn hc C hC R hR k hk F hF p tv.2).2 tv.1 ht
        exact (div_le_one (pow_pos (ModelIdentities.s_pos ht) _)).mp hratio.2
      have hmem : P tv ∈ B := hdist.trans_lt hlt
      have hI : tv.1 ∈ Icc 0 L := ⟨ht0.le, hlt.le⟩
      simpa only [f, indicator_of_mem hmem, hdist, indicator_of_mem hI, G,
        abs_of_pos (ModelIdentities.s_pos ht)] using
        weighted_cotangent_bound hn ht (hreg.2.2.2.1 tv) hj_le
    · have hmem : P tv ∉ B := fun h => hlt (hdist ▸ h)
      simpa only [f, indicator_of_notMem hmem, zero_mul, norm_zero] using hG_nonneg
  · have hj_zero : j tv = 0 := indicator_of_notMem hd _
    simpa only [hj_zero, mul_zero, norm_zero] using hG_nonneg

theorem locallyIntegrableOn_comparisonBall_conditional
    (transfer : Specs.Geo0701.PolarIntegration.integrable_iffType.{u})
    (radial : Specs.Geo0701.PolarIntegration.polar_distanceType.{u}) :
    Specs.Geo0701.RadialWeightIntegrable.locallyIntegrableOn_comparisonBallType.{u} := by
  intro n M _ _ S g hn hc C hC R hR k hk F hF p
  let : MeasurableSpace M := borel M
  intro x hx
  change ENNReal.ofReal (lengthDistance g p x) < b k at hx
  obtain ⟨a, hxa, hab⟩ := exists_between hx
  have hat : a ≠ ⊤ := ne_top_of_lt hab
  have ha0 : a ≠ 0 := ne_of_gt (bot_le.trans_lt hxa)
  let L := a.toReal
  have hL : 0 < L := ENNReal.toReal_pos ha0 hat
  have hLa : ENNReal.ofReal L = a := ENNReal.ofReal_toReal hat
  have hxL : x ∈ metricBall g p L := by
    apply (ENNReal.ofReal_lt_ofReal_iff hL).mp
    rwa [hLa]
  exact ⟨metricBall g p L,
    mem_nhdsWithin_of_mem_nhds
      ((P202.Geometry.PolarVolumeIntegration.metricBall_open g p L).mem_nhds hxL),
    integrableOn_ball_conditional transfer radial S g hn hc C hC R hR k hk F hF p L hL
      (hLa ▸ hab)⟩

end Geo0701.RadialWeightIntegrable

universe v8_closure_3838d4f67f8844b0_u0
theorem _root_.«Geo0701».«RadialWeightIntegrable».«integrableOn_ball» : _root_.«Specs».«Geo0701».«RadialWeightIntegrable».«integrableOn_ballType».{v8_closure_3838d4f67f8844b0_u0} :=
  @_root_.«Geo0701».«RadialWeightIntegrable».«integrableOn_ball_conditional».{v8_closure_3838d4f67f8844b0_u0} (@_root_.«Geo0701».«PolarIntegration».«integrable_iff».{v8_closure_3838d4f67f8844b0_u0}) (@_root_.«Geo0701».«PolarIntegration».«polar_distance».{v8_closure_3838d4f67f8844b0_u0})
theorem _root_.«Geo0701».«RadialWeightIntegrable».«locallyIntegrableOn_comparisonBall» : _root_.«Specs».«Geo0701».«RadialWeightIntegrable».«locallyIntegrableOn_comparisonBallType».{v8_closure_3838d4f67f8844b0_u0} :=
  @_root_.«Geo0701».«RadialWeightIntegrable».«locallyIntegrableOn_comparisonBall_conditional».{v8_closure_3838d4f67f8844b0_u0} (@_root_.«Geo0701».«PolarIntegration».«integrable_iff».{v8_closure_3838d4f67f8844b0_u0}) (@_root_.«Geo0701».«PolarIntegration».«polar_distance».{v8_closure_3838d4f67f8844b0_u0})
