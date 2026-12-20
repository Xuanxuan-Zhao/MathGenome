import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Substitution
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open MeasureTheory Set
open scoped ENNReal

namespace Geo0702.Causal.Substitution

private theorem aemeasurable_withDensity_deriv {s : ℝ → ℝ} {u v : ℝ}
    (hs : AbsolutelyContinuousOnInterval s u v) (huv : u ≤ v) :
    AEMeasurable s ((volume.restrict (Icc u v)).withDensity
      (fun t ↦ ENNReal.ofReal (deriv s t))) := by
  have hc : ContinuousOn s (Icc u v) := by
    simpa only [uIcc_of_le huv] using hs.continuousOn
  exact (hc.aemeasurable measurableSet_Icc).mono_ac (withDensity_absolutelyContinuous _ _)

private theorem lintegral_deriv_Icc {s : ℝ → ℝ} {u x : ℝ} (hux : u ≤ x)
    (hs : AbsolutelyContinuousOnInterval s u x) (hm : MonotoneOn s (Icc u x)) :
    (∫⁻ t in Icc u x, ENNReal.ofReal (deriv s t)) = ENNReal.ofReal (s x - s u) := by
  have hi : Integrable (deriv s) (volume.restrict (Icc u x)) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact hs.intervalIntegrable_deriv.1
  have hn : 0 ≤ᵐ[volume.restrict (Icc u x)] deriv s := by
    rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc,
      ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun t ht ↦ by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hm.derivWithin_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hux, hs.integral_deriv_eq_sub]

/-- The preimage of a half-line ending in the image interval ends at the
last point of its level set, so it includes the whole endpoint plateau. -/
private theorem preimage_Iic_inter_Icc {s : ℝ → ℝ} {u v y : ℝ} (huv : u ≤ v)
    (hc : ContinuousOn s (Icc u v)) (hm : MonotoneOn s (Icc u v))
    (hy : y ∈ Icc (s u) (s v)) :
    ∃ x ∈ Icc u v, s x = y ∧ s ⁻¹' Iic y ∩ Icc u v = Icc u x := by
  obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc huv hc hy
  have hk : IsCompact (Icc u v ∩ s ⁻¹' {y}) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x, hx⟩ := hk.exists_isGreatest ⟨z, hz, hzy⟩
  have hxv : x ∈ Icc u v := hx.1.1
  have hxy : s x = y := hx.1.2
  refine ⟨x, hxv, hxy, Set.ext fun t ↦ ?_⟩
  change (s t ≤ y ∧ t ∈ Icc u v) ↔ t ∈ Icc u x
  constructor
  · rintro ⟨hty, ht⟩
    refine ⟨ht.1, le_of_not_gt fun hxt ↦ ?_⟩
    have htx : s t = y := hty.antisymm (hxy ▸ hm hxv ht hxt.le)
    exact hxt.not_ge (hx.2 ⟨ht, htx⟩)
  · intro ht
    have htv : t ∈ Icc u v := ⟨ht.1, ht.2.trans hxv.2⟩
    exact ⟨hxy ▸ hm htv hxv ht.2, htv⟩

theorem mapDerivMeasure : Specs.mapDerivMeasure := by
  intro s a b u v hau huv hvb hs hm
  have hab := hau.trans (huv.trans hvb)
  have huvab : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
  have hsuv : AbsolutelyContinuousOnInterval s u v :=
    hs.mono (by simpa only [uIcc_of_le huv, uIcc_of_le hab] using huvab)
  have hmuv := hm.mono huvab
  have hc : ContinuousOn s (Icc u v) := by
    simpa only [uIcc_of_le huv] using hsuv.continuousOn
  have hmass {x : ℝ} (hx : x ∈ Icc u v) :
      (∫⁻ t in Icc u x, ENNReal.ofReal (deriv s t)) = ENNReal.ofReal (s x - s u) := by
    have hsub : Icc u x ⊆ Icc u v := Icc_subset_Icc le_rfl hx.2
    exact lintegral_deriv_Icc hx.1
      (hsuv.mono (by simpa only [uIcc_of_le hx.1, uIcc_of_le huv] using hsub))
      (hmuv.mono hsub)
  symm
  apply Measure.ext_of_Iic
  intro y
  symm
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_withDensity_deriv hsuv huv)
    measurableSet_Iic, withDensity_apply', Measure.restrict_restrict' measurableSet_Icc,
    Measure.restrict_apply measurableSet_Iic]
  by_cases hlow : y < s u
  · have hsource : s ⁻¹' Iic y ∩ Icc u v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨hty, ht⟩
      exact hlow.not_ge ((hmuv (left_mem_Icc.mpr huv) ht ht.1).trans hty)
    have htarget : Iic y ∩ Icc (s u) (s v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨hty, ht⟩
      exact hlow.not_ge (ht.1.trans hty)
    simp [hsource, htarget]
  by_cases hhigh : s v ≤ y
  · have hsource : s ⁻¹' Iic y ∩ Icc u v = Icc u v :=
      inter_eq_right.mpr fun t ht ↦ (hmuv ht (right_mem_Icc.mpr huv) ht.2).trans hhigh
    have htarget : Iic y ∩ Icc (s u) (s v) = Icc (s u) (s v) :=
      inter_eq_right.mpr fun _ ht ↦ ht.2.trans hhigh
    rw [hsource, htarget, hmass (right_mem_Icc.mpr huv), Real.volume_Icc]
  · have hy : y ∈ Icc (s u) (s v) := ⟨le_of_not_gt hlow, (lt_of_not_ge hhigh).le⟩
    obtain ⟨x, hx, hxy, hsource⟩ := preimage_Iic_inter_Icc huv hc hmuv hy
    have htarget : Iic y ∩ Icc (s u) (s v) = Icc (s u) y := by
      ext t
      exact ⟨fun ⟨hty, ht⟩ ↦ ⟨ht.1, hty⟩,
        fun ht ↦ ⟨ht.2, ht.1, ht.2.trans hy.2⟩⟩
    rw [hsource, htarget, hmass hx, hxy, Real.volume_Icc]

theorem lintegralCompMulDeriv : Specs.lintegralCompMulDeriv := by
  intro s a b u v hau huv hvb hs hm F hF
  have hsuv : AbsolutelyContinuousOnInterval s u v := hs.mono (by
    rw [uIcc_of_le huv, uIcc_of_le (hau.trans (huv.trans hvb))]
    exact Icc_subset_Icc hau hvb)
  have hmeas := aemeasurable_withDensity_deriv hsuv huv
  have h := lintegral_map' hF.aemeasurable hmeas
  rw [mapDerivMeasure s a b u v hau huv hvb hs hm] at h
  rw [lintegral_withDensity_eq_lintegral_mul₀' (g := fun t ↦ F (s t))
    (measurable_deriv s).ennreal_ofReal.aemeasurable
    (hF.comp_aemeasurable hmeas)] at h
  simpa only [Pi.mul_apply, mul_comm] using h.symm

theorem weightedNullPreimage : Specs.weightedNullPreimage := by
  intro s a b u v hau huv hvb hs hm N hN
  have hsuv : AbsolutelyContinuousOnInterval s u v := hs.mono (by
    rw [uIcc_of_le huv, uIcc_of_le (hau.trans (huv.trans hvb))]
    exact Icc_subset_Icc hau hvb)
  apply Measure.preimage_null_of_map_null (aemeasurable_withDensity_deriv hsuv huv)
  rw [mapDerivMeasure s a b u v hau huv hvb hs hm]
  exact Measure.absolutelyContinuous_restrict hN

end Geo0702.Causal.Substitution
