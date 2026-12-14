import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0502
import MathGenome.Internal.RiemannianGeometry01.Geo0701.NormalDistanceBall
import MathGenome.Internal.RiemannianGeometry01.Geo0701.NormalPolarIntegral
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LowerDensity
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.BishopGromov

set_option autoImplicit false

open scoped ENNReal Topology
open Set Filter MeasureTheory
open P202.PolarIntegrationData
open Specs.Geo0701.ModelFunctions

namespace Geo0701.C0502

universe u

theorem volume_lower_bound : Geo0701Specs.C0502.volume_lower_boundType.{u} := by
  intro n M _ _ S g hn C hC T hT F hF k hk p R hR hb hinj
  let w : ℝ → ℝ := fun t => sValue k t ^ (n - 1)
  have hw : Continuous w :=
    (continuous_iff_continuousAt.mpr fun t =>
      (P202.Geometry.ConstantCurvaturePolar.s_derivative k t).continuousAt).pow _
  have hmem (t : ℝ) (ht : 0 < t) (htR : t < R) :
      t ∈ comparisonIntervalValue k :=
    (Geo0701.ModelFunctions.mem_comparisonInterval k t).2
      ⟨ht, ((ENNReal.ofReal_lt_ofReal_iff hR).2 htR).trans_le hb⟩
  have hsmaller (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ < R) :
      omega n * ENNReal.ofReal (∫ t in (0 : ℝ)..ρ, w t) ≤ ballVolume g p ρ := by
    obtain ⟨⟨r, E, c, hρr, hE, hc⟩, _, himage⟩ :=
      NormalDistanceBall.smaller_ball g C hC F hF p R hR hinj ρ hρ hρR
    rw [ballVolume, metricBall, ← himage,
      NormalPolarIntegral.volume_exp_ball g hn C F hF p E hE r c hc ρ hρ hρr]
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 ρ)] w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact pow_nonneg (P202.Geometry.PolarDensityComparison.model_positive
        (hmem t ht.1 (ht.2.trans hρR))).le _
    have hint : Integrable w (volume.restrict (Ioo 0 ρ)) :=
      (hw.intervalIntegrable 0 ρ).1.mono_set Ioo_subset_Ioc_self
    rw [intervalIntegral.integral_of_le hρ.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal hint hnonneg,
      ← lintegral_const_mul _ hw.measurable.ennreal_ofReal]
    apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    rw [mul_comm, ← P202.Geometry.BishopGromov.sphere_mass g p, ← lintegral_const]
    apply lintegral_mono
    intro v
    have htR := ht.2.trans hρR
    have hprecut := NormalDistanceBall.before_cut g C hC F hF p R hR hinj v t ht.1 htR
    exact ENNReal.ofReal_le_ofReal
      (LowerDensity.density_lower_bound hC hT hF hn p v (hmem t ht.1 htR) hprecut.2.2
        (fun a _ X _ hX => hk (F.curve ⟨p, v.val⟩ a).1 X _ hX)).2.2
  have hmodel : Continuous (fun r : ℝ => ∫ t in (0 : ℝ)..r, w t) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 r)
      hw.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).continuousAt
  have hω : omega n ≠ ⊤ := by
    rw [← P202.Geometry.BishopGromov.sphere_mass g p]
    have := P202.Geometry.PolarVolumeDensity.sphere_finite g p
    exact measure_ne_top _ _
  have hvolume := P202.Geometry.PolarVolumeIntegration.ball_volume_left_limit S g p R hR
  have hlimit : Tendsto (fun r : ℝ =>
      omega n * ENNReal.ofReal (∫ t in (0 : ℝ)..r, w t)) (𝓝[<] R)
      (𝓝 (omega n * ENNReal.ofReal (∫ t in (0 : ℝ)..R, w t))) :=
    ((ENNReal.continuous_const_mul hω).comp
      (ENNReal.continuous_ofReal.comp hmodel)).continuousAt.continuousWithinAt
  apply le_of_tendsto_of_tendsto hlimit hvolume
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hR)] with r hr hpos
  exact hsmaller r hpos hr

end Geo0701.C0502
