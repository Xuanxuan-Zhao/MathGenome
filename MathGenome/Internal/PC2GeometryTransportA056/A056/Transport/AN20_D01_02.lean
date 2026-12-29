import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D01_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTSubgradientImage
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDensityVersions

open MeasureTheory Filter
open scoped ENNReal
namespace A056.OTTransportData

theorem alexandrov : Spec.alexandrov := by
  intro n μ ν f g Λ u T S hi sol m MA image
  obtain ⟨_, _, _, _, _, him⟩ := subgradientImage hi sol
  obtain ⟨hf, hg, hμ, hν, _, _, ho, _, hΛ, hp, hz⟩ := hi
  obtain ⟨_, _, _, ht, hd, _, _, hS, _, hinv⟩ := sol
  have hT := ht.1.1
  have hm : (μ : Measure (E n)).map T = (ν : Measure (E n)) :=
    congrArg ProbabilityMeasure.toMeasure ht.1.2
  have pull : ∀ p : E n → Prop, (∀ᵐ y ∂m.restrict Λ, p y) →
      ∀ᵐ x ∂(μ : Measure (E n)), p (T x) := by
    intro p h
    have hv : ∀ᵐ y ∂(ν : Measure (E n)), p y := by
      apply (OT.density_ae hg.aemeasurable hν.symm _).mpr
      filter_upwards [(ae_restrict_iff' ho.measurableSet).mp h] with y hy hypos
      exact hy (by by_contra he; exact hypos.ne' (hz y he))
    rw [← hm] at hv
    exact ae_of_ae_map hT.aemeasurable hv
  have good := OT.density_map_bounds hg.aemeasurable hν.symm hT.aemeasurable hm
  have good' := (OT.density_ae hf.aemeasurable hμ.symm _).mp good
  constructor
  · intro D F hD hF
    apply (OT.density_ae hf.aemeasurable hμ.symm _).mp
    rw [← hm] at hΛ
    filter_upwards [hD, pull (· ∈ F) (ae_restrict_of_ae hF), hd,
      ae_of_ae_map hT.aemeasurable hΛ, good] with x hx hy hu hl hg'
    exact ⟨hx, hy, hu, hl, hg'⟩
  intro A hA
  obtain ⟨_, hnull, hmass, hw⟩ := him A hA
  have hAf : (μ : Measure (E n)) A = ∫⁻ x in A, f x ∂m := by
    rw [hμ, withDensity_apply f hA]
  refine ⟨hnull, hmass, hw.trans hAf, ?_⟩
  let H : E n → ℝ≥0∞ := fun y => A.indicator 1 (S y)
  have hH : Measurable H := (measurable_one.indicator hA).comp hS
  have transfer : MA A = ∫⁻ x in A, (g (T x))⁻¹ ∂(μ : Measure (E n)) := by
    calc
      MA A = ∫⁻ y in Λ, H y ∂m := by
        unfold MA H
        rw [← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA) hS]
      _ = ∫⁻ y, {z | 0 < g z}.indicator H y ∂m := by
        rw [← lintegral_indicator ho.measurableSet]
        apply lintegral_congr_ae
        filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hp] with y hy
        by_cases hl : y ∈ Λ
        · simp [hl, hy hl]
        · simp [hl, hz y hl]
      _ = ∫⁻ y, H y / g y ∂(ν : Measure (E n)) :=
        (OT.density_ratio hg.aemeasurable hν.symm H).symm
      _ = ∫⁻ x, H (T x) / g (T x) ∂(μ : Measure (E n)) := by
        rw [← hm, lintegral_map (f := fun y => H y / g y) (hH.div hg) hT]
      _ = _ := by
        rw [← lintegral_indicator hA]
        apply lintegral_congr_ae
        filter_upwards [hinv] with x hx
        by_cases ha : x ∈ A <;> simp [H, hx, ha, div_eq_mul_inv]
  rw [transfer]
  constructor
  · rw [← lintegral_indicator hA, OT.density_lintegral hf.aemeasurable hμ.symm,
      ← lintegral_indicator hA]
    apply lintegral_congr_ae
    filter_upwards [good'] with x hx
    by_cases ha : x ∈ A
    · by_cases hfx : 0 < f x
      · simp [ha, hfx, hx hfx, div_eq_mul_inv]
      · have he : f x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hfx)
        simp [ha, he]
    · simp [ha]
  · intro a b _ _ hab
    have hb := pull _ hab
    rw [← hAf, ← Measure.restrict_apply_univ (μ := (μ : Measure (E n))) A,
      ← lintegral_const, ← lintegral_const]
    constructor
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hb] with x hx
      exact ENNReal.inv_le_inv.mpr hx.2
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hb] with x hx
      exact ENNReal.inv_le_inv.mpr hx.1

end A056.OTTransportData
