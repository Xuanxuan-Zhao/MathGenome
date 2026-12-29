import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDensityVersions

open MeasureTheory Filter
open scoped ENNReal
namespace A056.OT

theorem density_ae : Spec.density_ae := by
  intro X m μ σ u hu he p
  rw [← he, ae_withDensity_iff' hu]
  simp only [pos_iff_ne_zero]

theorem density_null : Spec.density_null := by
  intro X m μ σ u hu he s
  rw [← he, withDensity_apply_eq_zero' hu, Set.inter_comm]
  simp only [pos_iff_ne_zero]

theorem density_bounds : Spec.density_bounds := by
  intro X m μ σ hμ u hu he
  have hfin : ∀ᵐ x ∂σ, u x < ∞ := by
    apply ae_lt_top' hu
    rw [← setLIntegral_univ, ← withDensity_apply u MeasurableSet.univ, he]
    exact measure_ne_top _ _
  refine ⟨hfin, (density_ae hu he _).mpr ?_⟩
  exact hfin.mono fun x hx hp => ⟨hp, hx⟩

theorem density_exists : Spec.density_exists := by
  intro X m μ σ hμ hσ hac
  have he := Measure.withDensity_rnDeriv_eq μ σ hac
  have hm := Measure.measurable_rnDeriv μ σ
  exact ⟨_, hm, he, density_bounds hm.aemeasurable he⟩

theorem density_version : Spec.density_version := by
  intro X m μ σ u hu he
  refine ⟨hu.mk u, hu.measurable_mk, hu.ae_eq_mk, ?_, (withDensity_congr_ae hu.ae_eq_mk).symm.trans he⟩
  apply (density_ae hu he (fun x => u x = hu.mk u x)).mpr
  exact hu.ae_eq_mk.mono fun _ hx _ => hx

theorem density_unique : Spec.density_unique := by
  intro X m σ hσ u v hu hv
  exact (withDensity_eq_iff_of_sigmaFinite hu hv).mp

theorem density_lintegral : Spec.density_lintegral := by
  intro X m μ σ hμ u hu he h
  have hf := (density_bounds hu he).1
  rw [← he]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable₀ σ hu hf h

theorem density_real_integral : Spec.density_real_integral := by
  intro X m μ σ hμ u hu he h
  have hf := (density_bounds hu he).1
  rw [← he]
  exact integral_withDensity_eq_integral_toReal_smul₀ hu hf h

theorem density_integral : Spec.density_integral := by
  intro X m μ σ hμ u hu he h
  unfold integral
  rw [density_lintegral hu he, density_lintegral hu he]

theorem density_ratio : Spec.density_ratio := by
  intro X m μ σ hμ u hu he h
  rw [density_lintegral hu he]
  apply lintegral_congr_ae
  filter_upwards [(density_bounds hu he).1] with x hx
  by_cases hp : 0 < u x
  · rw [Set.indicator_of_mem (show x ∈ {y | 0 < u y} from hp), mul_comm,
      ENNReal.div_mul_cancel hp.ne' hx.ne]
  · have hz : u x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hp)
    rw [Set.indicator_of_notMem (show x ∉ {y | 0 < u y} from hp), hz, zero_mul]

theorem density_map_bounds : Spec.density_map_bounds := by
  intro X Y m n μ ν σ hν u T hu he hT hmap
  have hb := (density_bounds hu he).2
  rw [← hmap] at hb
  exact ae_of_ae_map hT hb

end A056.OT
