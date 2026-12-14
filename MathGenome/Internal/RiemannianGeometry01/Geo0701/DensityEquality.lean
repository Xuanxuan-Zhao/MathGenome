import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.DensityEquality
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.BishopGromov
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

set_option autoImplicit false

open scoped ENNReal

namespace Geo0701.DensityEquality

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
  P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.CurvatureData P202.PolarComparisonData
  P202.PolarVolumeData P202.PolarIntegrationData P202.Geometry
open Set MeasureTheory
open ModelFunctions

universe u

theorem ae_truncatedDensity_eq : Specs.Geo0701.DensityEquality.ae_truncatedDensity_eqType.{u} := by
  intro n M _ _ S g hn hc C hC R hR k hk F hF p r hr hb hvolume
  let I := Ioo (0 : ℝ) r
  let ν := sphereMeasure g p
  let μ := (volume.restrict I).prod ν
  let j := truncatedDensity g F p
  let w : ℝ → ℝ := fun t => s k t ^ (n - 1)
  let W : ℝ × P202.CutTimeData.UnitDirection g p → ℝ := fun tv => w tv.1
  change j =ᵐ[μ] W
  change ballVolume g p r = omega n * ENNReal.ofReal (∫ t in (0 : ℝ)..r, w t)
    at hvolume
  have : IsFiniteMeasure ν := PolarVolumeDensity.sphere_finite g p
  have hwc : Continuous w := (ModelIdentities.contDiff_s k).continuous.pow _
  have hwpos (t : ℝ) (ht : t ∈ I) : 0 < w t := by
    exact pow_pos (ModelIdentities.s_pos ((mem_comparisonInterval k t).2
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hb⟩)) _
  have hwmeas : Measurable W := hwc.measurable.comp measurable_fst
  have hreg := PolarVolumeDensity.regularity S g hn hc C hC R hR F hF p
  have hjmeas : Measurable j := hreg.2.2.1
  have hjnonneg (tv : ℝ × P202.CutTimeData.UnitDirection g p) : 0 ≤ j tv :=
    hreg.2.2.2.1 tv
  have hrad : ∀ᵐ t ∂volume.restrict I, t ∈ I := ae_restrict_mem measurableSet_Ioo
  have hprod : ∀ᵐ tv ∂μ, tv.1 ∈ I := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage
      (measurable_fst : Measurable (Prod.fst : ℝ × P202.CutTimeData.UnitDirection g p → ℝ)))).2
    exact hrad.mono fun _ ht => ae_of_all _ fun _ => ht
  have hjle : j ≤ᵐ[μ] W := by
    filter_upwards [hprod] with tv ht
    have ht' := (mem_comparisonInterval k tv.1).2
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hb⟩
    have hratio := ((PolarDensityComparison.truncated_comparison S g hn hc C hC R hR
      k hk F hF p tv.2).2 tv.1 ht').2
    change j tv / w tv.1 ≤ 1 at hratio
    simpa only [one_mul] using (div_le_iff₀ (hwpos tv.1 ht)).1 hratio
  have hwi : Integrable w (volume.restrict I) :=
    (hwc.intervalIntegrable 0 r).1.mono_set Ioo_subset_Ioc_self
  have hWi : Integrable W μ := hwi.comp_fst ν
  have hji : Integrable j μ := hWi.mono' hjmeas.aestronglyMeasurable
    (hjle.mono fun tv h => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hjnonneg tv)] using h)
  have hjint : (∫⁻ tv, ENNReal.ofReal (j tv) ∂μ) = ballVolume g p r := by
    rw [lintegral_prod _ hjmeas.ennreal_ofReal.aemeasurable]
    exact (PolarVolumeIntegration.ball_integral S g hn hc C hC R hR F hF p r hr).symm
  have hWint : (∫⁻ tv, ENNReal.ofReal (W tv) ∂μ) =
      omega n * ENNReal.ofReal (∫ t in (0 : ℝ)..r, w t) := by
    rw [lintegral_prod _ hwmeas.ennreal_ofReal.aemeasurable]
    change (∫⁻ t in I, ∫⁻ _v, ENNReal.ofReal (w t) ∂ν) = _
    simp only [lintegral_const]
    rw [lintegral_mul_const _ hwc.measurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hwi (hrad.mono fun t ht => (hwpos t ht).le),
      intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]
    rw [mul_comm, BishopGromov.sphere_mass g p]
  have hjfinite : (∫⁻ tv, ENNReal.ofReal (j tv) ∂μ) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (ae_of_all μ hjnonneg)).1 hji.2).ne
  have heq := ae_eq_of_ae_le_of_lintegral_le
    (hjle.mono fun _ h => ENNReal.ofReal_le_ofReal h) hjfinite
    hwmeas.ennreal_ofReal.aemeasurable (by rw [hjint, hWint, hvolume])
  filter_upwards [heq, hprod] with tv h ht
  exact (ENNReal.ofReal_eq_ofReal_iff (hjnonneg tv) (hwpos tv.1 ht).le).mp h

end Geo0701.DensityEquality
