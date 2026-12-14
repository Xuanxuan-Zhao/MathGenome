import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeightedEquality

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Geo0701

theorem weightedMeanEquality (a w : ℝ → ℝ) (r R : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : Measurable ((Ioo 0 R).domRestrict a))
    (haBounds : ∀ t ∈ Ioo 0 R, a t ∈ Icc 0 1)
    (haAnti : AntitoneOn a (Ioo 0 R))
    (haLimit : Tendsto a (𝓝[Ioo 0 R] 0) (𝓝 1))
    (hw : ContinuousOn w (Icc 0 R))
    (hwPos : ∀ t ∈ Ioo 0 R, 0 < w t)
    (heq : (∫ t in (0 : ℝ)..r, a t * w t) / (∫ t in (0 : ℝ)..r, w t) =
      (∫ t in (0 : ℝ)..R, a t * w t) / (∫ t in (0 : ℝ)..R, w t)) :
    (∫ t in (0 : ℝ)..r, a t * w t) / (∫ t in (0 : ℝ)..r, w t) = 1 ∧
      (∫ t in (0 : ℝ)..R, a t * w t) / (∫ t in (0 : ℝ)..R, w t) = 1 := by
  have hR : 0 < R := hr.trans hrR
  have hwr : IntervalIntegrable w volume 0 r :=
    (hw.mono (Icc_subset_Icc le_rfl hrR.le)).intervalIntegrable_of_Icc hr.le
  have hwt : IntervalIntegrable w volume r R :=
    (hw.mono (Icc_subset_Icc hr.le le_rfl)).intervalIntegrable_of_Icc hrR.le
  have haw : IntegrableOn (fun t => a t * w t) (Ioo 0 R) := by
    have hwInt : IntegrableOn w (Ioo 0 R) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).1
        (hw.intervalIntegrable_of_Icc hR.le)
    obtain ⟨a', ha', ha'Eq⟩ :=
      (MeasurableEmbedding.subtype_coe (s := Ioo (0 : ℝ) R) measurableSet_Ioo).exists_measurable_extend
        ha (fun _ => ⟨0⟩)
    have haMeas : AEMeasurable a (volume.restrict (Ioo 0 R)) := by
      refine ⟨a', ha', ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (congrFun ha'Eq ⟨t, ht⟩).symm
    have hwMeas : AEMeasurable w (volume.restrict (Ioo 0 R)) :=
      (hw.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
    refine Integrable.mono_nonneg hwInt (haMeas.mul hwMeas).aestronglyMeasurable ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg (haBounds t ht).1 (hwPos t ht).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_le_of_le_one_left (hwPos t ht).le (haBounds t ht).2
  have hawr : IntervalIntegrable (fun t => a t * w t) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).2
      (haw.mono_set (Ioo_subset_Ioo le_rfl hrR.le))
  have hawt : IntervalIntegrable (fun t => a t * w t) volume r R :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrR.le).2
      (haw.mono_set (Ioo_subset_Ioo hr.le le_rfl))
  have hrMem : r ∈ Ioo 0 R := ⟨hr, hrR⟩
  have hPosr : 0 < ∫ t in (0 : ℝ)..r, w t :=
    intervalIntegral_pos_of_pos_on hwr (fun t ht => hwPos t ⟨ht.1, ht.2.trans hrR⟩) hr
  have hPost : 0 < ∫ t in r..R, w t :=
    intervalIntegral_pos_of_pos_on hwt (fun t ht => hwPos t ⟨hr.trans ht.1, ht.2⟩) hrR
  have hwAdd := integral_add_adjacent_intervals hwr hwt
  have hawAdd := integral_add_adjacent_intervals hawr hawt
  have hPosR : 0 < ∫ t in (0 : ℝ)..R, w t := hwAdd ▸ add_pos hPosr hPost

  -- Equality of the total and initial means gives the same mean on the tail.
  let m := (∫ t in (0 : ℝ)..r, a t * w t) / (∫ t in (0 : ℝ)..r, w t)
  have hmR : m = (∫ t in (0 : ℝ)..R, a t * w t) / (∫ t in (0 : ℝ)..R, w t) := heq
  have hmFirst : m * (∫ t in (0 : ℝ)..r, w t) = ∫ t in (0 : ℝ)..r, a t * w t :=
    div_mul_cancel₀ _ hPosr.ne'
  have hmTail : m * (∫ t in r..R, w t) = ∫ t in r..R, a t * w t := by
    have hmTotal := (eq_div_iff hPosR.ne').1 hmR
    rw [← hwAdd, ← hawAdd, mul_add, hmFirst] at hmTotal
    exact add_left_cancel hmTotal
  have hmUpper : m ≤ a r := by
    apply le_of_mul_le_mul_right _ hPost
    rw [hmTail, ← intervalIntegral.integral_const_mul]
    refine integral_mono_on_of_le_Ioo hrR.le hawt (hwt.const_mul (a r)) ?_
    intro t ht
    have htMem : t ∈ Ioo 0 R := ⟨hr.trans ht.1, ht.2⟩
    exact mul_le_mul_of_nonneg_right (haAnti hrMem htMem ht.1.le) (hwPos t htMem).le

  -- A value below one at r would force a strictly larger initial mean.
  have har : a r = 1 := by
    refine le_antisymm (haBounds r hrMem).2 (le_of_not_gt ?_)
    intro hlt
    have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), a r < a t := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
      exact (tendsto_order.1 haLimit).1 (a r) hlt
    obtain ⟨d, hd, hdNear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hNear
    have hStrict : (∫ t in (0 : ℝ)..r, a r * w t) < ∫ t in (0 : ℝ)..r, a t * w t := by
      refine integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
        hr.le (hwr.const_mul (a r)) hawr ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have htMem : t ∈ Ioo 0 R := ⟨ht.1, ht.2.trans_lt hrR⟩
        exact mul_le_mul_of_nonneg_right (haAnti htMem hrMem ht.2) (hwPos t htMem).le
      · have hsmall : Ioo (0 : ℝ) (min d r) ⊆ {t | a r * w t < a t * w t} := by
          intro t ht
          have hdr := lt_of_lt_of_le ht.2 (min_le_right d r)
          exact mul_lt_mul_of_pos_right (hdNear ⟨ht.1, ht.2.trans_le (min_le_left d r)⟩)
            (hwPos t ⟨ht.1, hdr.trans hrR⟩)
        have hsubset : Ioo (0 : ℝ) (min d r) ⊆ Ioc 0 r :=
          Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc le_rfl (min_le_right d r))
        have hpos : 0 < volume.restrict (Ioc 0 r) (Ioo (0 : ℝ) (min d r)) := by
          rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsubset]
          exact (Measure.measure_Ioo_pos volume).2 (lt_min hd hr)
        exact (hpos.trans_le (measure_mono hsmall)).ne'
    rw [intervalIntegral.integral_const_mul, ← hmFirst] at hStrict
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hmUpper hPosr.le)) hStrict

  have hmLower : a r ≤ m := by
    apply le_of_mul_le_mul_right _ hPosr
    rw [hmFirst, ← intervalIntegral.integral_const_mul]
    refine integral_mono_on_of_le_Ioo hr.le (hwr.const_mul (a r)) hawr ?_
    intro t ht
    have htMem : t ∈ Ioo 0 R := ⟨ht.1, ht.2.trans hrR⟩
    exact mul_le_mul_of_nonneg_right (haAnti htMem hrMem ht.2.le) (hwPos t htMem).le
  have hmOne : m = 1 := (le_antisymm hmUpper hmLower).trans har
  exact ⟨hmOne, hmR.symm.trans hmOne⟩

end Geo0701
