import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeGeometry
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.Muckenhoupt
import Mathlib.MeasureTheory.Integral.MeanInequalities

open MeasureTheory
open scoped ENNReal

namespace AN06.Weighted

open AN06.Geometry

variable {d : ℕ} {p q : ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem cube_volume_ne_zero (Q : Cube d) : volume (cubeSet Q) ≠ 0 := by
  rw [volume_cubeSet]
  exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr Q.2.property).ne'

private theorem cube_volume_ne_top (Q : Cube d) : volume (cubeSet Q) ≠ ⊤ :=
  (isCompact_cubeSet Q).measure_lt_top.ne

private theorem weight_cube_ne_zero (hw : IsWeight w) (Q : Cube d) :
    weightMeasure w (cubeSet Q) ≠ 0 := by
  have h := hw.weightAverage_pos Q
  rw [weightAverage_eq_measure_div, ENNReal.div_pos_iff] at h
  exact h.1

private theorem weight_cube_ne_top (hw : IsWeight w) (Q : Cube d) :
    weightMeasure w (cubeSet Q) ≠ ⊤ := by
  have h := hw.weightAverage_lt_top Q
  rw [weightAverage_eq_measure_div] at h
  intro htop
  rw [htop, ENNReal.top_div_of_lt_top (cube_volume_ne_top Q).lt_top] at h
  exact (lt_irrefl _ h)

private theorem cube_product_le_characteristic (hp : p ≠ 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Cube d) :
    weightAverage w Q * (weightAverage (dualWeight p w) Q) ^ (p - 1) ≤
      apCharacteristic p w := by
  rw [apCharacteristic, ite_eq_right hp]
  exact le_iSup (fun R => weightAverage w R * (weightAverage (dualWeight p w) R) ^ (p - 1)) Q

private theorem a1_cube_bound (hw : IsAp 1 w) (Q : Cube d) :
    weightAverage w Q ≤ apCharacteristic 1 w * cubeEssInf w Q := by
  have hC : a1Characteristic w < ⊤ := by simpa [apCharacteristic] using hw.2.2
  rw [apCharacteristic, ite_eq_left rfl]
  exact (a1Characteristic_le_iff w hw.2.1 _ hC).mp le_rfl Q

private theorem ofReal_dual (p : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < w x) :
    ENNReal.ofReal (dualWeight p w x) = (ENNReal.ofReal (w x)) ^ (-(1 / (p - 1))) :=
  (ENNReal.ofReal_rpow_of_pos hx).symm

/-- The dual weight belongs to the class for the conjugate exponent, with exact characteristic. -/
theorem IsAp.duality (hp : 1 < p) (hw : IsAp p w) :
    IsAp (holderConjugate p) (dualWeight p w) ∧
      apCharacteristic (holderConjugate p) (dualWeight p w) =
        (apCharacteristic p w) ^ (1 / (p - 1)) := by
  have hc : p.HolderConjugate (holderConjugate p) := Real.HolderConjugate.conjExponent hp
  have hsub : holderConjugate p - 1 = 1 / (p - 1) := by
    unfold holderConjugate
    field_simp [hc.sub_one_ne_zero]
    ring
  have hdual : dualWeight (holderConjugate p) (dualWeight p w) =ᵐ[volume] w := by
    filter_upwards [hw.2.1.2.2] with x hx
    have hexp : -(1 / (p - 1)) * -(1 / (holderConjugate p - 1)) = 1 := by
      rw [hsub, one_div_one_div]
      field_simp [hc.sub_one_ne_zero]
    simp only [dualWeight, ← Real.rpow_mul hx.le, hexp, Real.rpow_one]
  have havg (Q : Cube d) :
      weightAverage (dualWeight (holderConjugate p) (dualWeight p w)) Q =
        weightAverage w Q := by
    unfold weightAverage
    rw [lintegral_congr_ae ((ae_restrict_of_ae hdual).mono fun x hx => congrArg ENNReal.ofReal hx)]
  have hpow : 0 < 1 / (p - 1) := one_div_pos.mpr hc.sub_one_pos
  have hchar :
      apCharacteristic (holderConjugate p) (dualWeight p w) =
        (apCharacteristic p w) ^ (1 / (p - 1)) := by
    rw [apCharacteristic, ite_eq_right hc.symm.lt.ne', apCharacteristic, ite_eq_right hp.ne']
    change _ =
      ENNReal.orderIsoRpow _ hpow (⨆ Q : Cube d,
        weightAverage w Q * (weightAverage (dualWeight p w) Q) ^ (p - 1))
    rw [OrderIso.map_iSup]
    refine congrArg iSup (funext fun Q => ?_)
    rw [ENNReal.orderIsoRpow_apply]
    rw [havg, hsub, ENNReal.mul_rpow_of_nonneg _ _ hpow.le,
      one_div, ENNReal.rpow_rpow_inv hc.sub_one_ne_zero, mul_comm]
  exact ⟨⟨hc.symm.lt.le, hw.isWeight_dualWeight hp,
    hchar ▸ ENNReal.rpow_lt_top_of_nonneg hpow.le hw.2.2.ne⟩, hchar⟩

/-- Lebesgue measure restricted to a set and scaled by the reciprocal volume of the cube. -/
private noncomputable def normalizedVolume (Q : Cube d) (E : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume (cubeSet Q))⁻¹ • volume.restrict E

private theorem normalizedVolume_univ (Q : Cube d) (E : Set (EuclideanSpace ℝ (Fin d))) :
    normalizedVolume Q E Set.univ = volume E / volume (cubeSet Q) := by
  rw [normalizedVolume, Measure.smul_apply, Measure.restrict_apply_univ]
  exact ENNReal.div_eq_inv_mul.symm

private theorem lintegral_normalizedVolume (Q : Cube d) (E : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    (∫⁻ x, f x ∂normalizedVolume Q E) = (∫⁻ x in E, f x) / volume (cubeSet Q) := by
  rw [normalizedVolume, lintegral_smul_measure]
  exact ENNReal.div_eq_inv_mul.symm

private theorem ae_normalizedVolume {Q : Cube d} {E : Set (EuclideanSpace ℝ (Fin d))}
    {P : EuclideanSpace ℝ (Fin d) → Prop} (h : ∀ᵐ x ∂volume.restrict E, P x) :
    ∀ᵐ x ∂normalizedVolume Q E, P x :=
  Measure.ae_smul_measure h _

private theorem lintegral_weight_normalizedVolume (Q : Cube d)
    (E : Set (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫⁻ x, ENNReal.ofReal (w x) ∂normalizedVolume Q E) =
      weightMeasure w E / volume (cubeSet Q) := by
  rw [lintegral_normalizedVolume, weightMeasure_apply]

private theorem ae_cubeEssInf_le (Q : Cube d) :
    ∀ᵐ x ∂volume.restrict (cubeSet Q), cubeEssInf w Q ≤ ENNReal.ofReal (w x) :=
  ae_essInf_le

private theorem subset_holder (hp : 1 < p) (hw : IsWeight w) (Q : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ cubeSet Q) :
    (volume E / volume (cubeSet Q)) ^ p ≤
      (weightMeasure w E / volume (cubeSet Q)) *
        (weightAverage (dualWeight p w) Q) ^ (p - 1) := by
  let μ := normalizedVolume Q E
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => ENNReal.ofReal (w x)
  have hc : p.HolderConjugate (holderConjugate p) := Real.HolderConjugate.conjExponent hp
  have hf : AEMeasurable f μ :=
    hw.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict.smul_measure _
  have hprod : (fun x => f x ^ (1 / p) * f x ^ (-(1 / p))) =ᵐ[μ] (fun _ => 1) := by
    filter_upwards [ae_normalizedVolume (Q := Q) (ae_restrict_of_ae (s := E) hw.2.2)] with x hx
    rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top,
      add_neg_cancel, ENNReal.rpow_zero]
  have hdual :
      (fun x => (f x ^ (-(1 / p))) ^ holderConjugate p) =ᵐ[μ]
        fun x => ENNReal.ofReal (dualWeight p w x) := by
    have hsub := hc.sub_one_mul_conj
    change (p - 1) * holderConjugate p = p at hsub
    have hexp : -(1 / p) * holderConjugate p = -(1 / (p - 1)) := by
      field_simp [hc.ne_zero, hc.sub_one_ne_zero]
      linear_combination -hsub
    filter_upwards [ae_normalizedVolume (Q := Q) (ae_restrict_of_ae (s := E) hw.2.2)] with x hx
    rw [← ENNReal.rpow_mul, hexp, ofReal_dual p hx]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc (hf.pow_const (1 / p))
    (hf.pow_const (-(1 / p)))
  change (∫⁻ x, f x ^ (1 / p) * f x ^ (-(1 / p)) ∂μ) ≤
    (∫⁻ x, (f x ^ (1 / p)) ^ p ∂μ) ^ (1 / p) *
      (∫⁻ x, (f x ^ (-(1 / p))) ^ holderConjugate p ∂μ) ^ (1 / holderConjugate p) at h
  rw [lintegral_congr_ae hprod, lintegral_one, lintegral_congr_ae hdual] at h
  simp_rw [one_div p, ENNReal.rpow_inv_rpow hc.ne_zero] at h
  have hpower := ENNReal.rpow_le_rpow h hc.nonneg
  have hdiv : 1 / holderConjugate p * p = p - 1 := by
    rw [one_div, inv_mul_eq_div, hc.div_conj_eq_sub_one]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hc.nonneg, ENNReal.rpow_inv_rpow hc.ne_zero,
    ← ENNReal.rpow_mul, hdiv, normalizedVolume_univ, lintegral_weight_normalizedVolume,
    lintegral_normalizedVolume] at hpower
  refine hpower.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ hc.sub_one_pos.le) _)
  exact ENNReal.div_le_div_right (lintegral_mono_set hE) _

private theorem subset_bound_mul (hw : IsAp p w) (Q : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ cubeSet Q) :
    (volume E / volume (cubeSet Q)) ^ p * weightMeasure w (cubeSet Q) ≤
      apCharacteristic p w * weightMeasure w E := by
  rcases hw.1.eq_or_lt with rfl | hp
  · have hlow : cubeEssInf w Q * volume E ≤ weightMeasure w E := by
      rw [weightMeasure_apply]
      calc
        _ = ∫⁻ _ in E, cubeEssInf w Q := (setLIntegral_const _ _).symm
        _ ≤ _ := lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset hE (ae_cubeEssInf_le Q))
    rw [ENNReal.rpow_one, div_eq_mul_inv, mul_assoc, mul_comm (volume (cubeSet Q))⁻¹,
      ← div_eq_mul_inv, ← weightAverage_eq_measure_div]
    calc
      _ ≤ volume E * (apCharacteristic 1 w * cubeEssInf w Q) :=
        mul_le_mul_right (a1_cube_bound hw Q) _
      _ = apCharacteristic 1 w * (cubeEssInf w Q * volume E) := by ac_rfl
      _ ≤ _ := mul_le_mul_right hlow _
  · calc
      _ ≤ (weightMeasure w E / volume (cubeSet Q) *
          (weightAverage (dualWeight p w) Q) ^ (p - 1)) * weightMeasure w (cubeSet Q) :=
        mul_le_mul_left (subset_holder hp hw.2.1 Q hE) _
      _ = (weightAverage w Q * (weightAverage (dualWeight p w) Q) ^ (p - 1)) *
          weightMeasure w E := by
        rw [weightAverage_eq_measure_div w Q]
        simp only [div_eq_mul_inv]
        ac_rfl
      _ ≤ _ := mul_le_mul_left (cube_product_le_characteristic hp.ne' w Q) _

/-- Lower bound for the relative weight of a measurable subset of a cube. -/
theorem IsAp.subset_bound (hw : IsAp p w) (Q : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (_hE : MeasurableSet E) (hEQ : E ⊆ cubeSet Q) :
    (apCharacteristic p w)⁻¹ * (volume E / volume (cubeSet Q)) ^ p ≤
      weightMeasure w E / weightMeasure w (cubeSet Q) := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (weight_cube_ne_zero hw.2.1 Q))
    (Or.inl (weight_cube_ne_top hw.2.1 Q))).mpr
  rw [mul_assoc, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_of_le_mul ((subset_bound_mul hw Q hEQ).trans_eq (mul_comm _ _))

/-- The weight of a concentric dilate is bounded by the Muckenhoupt doubling estimate. -/
theorem IsAp.doubling (hw : IsAp p w) (Q : Cube d) {t : ℝ} (ht : 1 ≤ t) :
    weightMeasure w (cubeSet (cubeDilate t (zero_lt_one.trans_le ht) Q)) ≤
      apCharacteristic p w * (ENNReal.ofReal t) ^ ((d : ℝ) * p) *
        weightMeasure w (cubeSet Q) := by
  have ht0 := zero_lt_one.trans_le ht
  have hsub : cubeSet Q ⊆ cubeSet (cubeDilate t ht0 Q) := by
    intro x hx i
    change |x i - Q.1 i| ≤ t * (Q.2 : ℝ) / 2
    exact (hx i).trans (by nlinarith [Q.2.property])
  have h := subset_bound_mul hw (cubeDilate t ht0 Q) hsub
  have hratio :
      volume (cubeSet Q) / volume (cubeSet (cubeDilate t ht0 Q)) =
        ((ENNReal.ofReal t) ^ d)⁻¹ := by
    rw [volume_cubeDilate]
    calc
      _ = (1 * volume (cubeSet Q)) / ((ENNReal.ofReal t) ^ d * volume (cubeSet Q)) := by
        rw [one_mul]
      _ = 1 / (ENNReal.ofReal t) ^ d :=
        ENNReal.mul_div_mul_right _ _ (cube_volume_ne_zero Q) (cube_volume_ne_top Q)
      _ = _ := one_div _
  rw [hratio, ENNReal.inv_rpow, ← ENNReal.rpow_natCast_mul, ← ENNReal.div_eq_inv_mul] at h
  have hbase : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht0
  exact ((ENNReal.div_le_iff_le_mul
    (Or.inl (ENNReal.rpow_pos hbase ENNReal.ofReal_ne_top).ne')
    (Or.inl (ENNReal.rpow_lt_top_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hw.1))
      ENNReal.ofReal_ne_top).ne)).mp h).trans_eq (by ac_rfl)

private theorem normalizedVolume_cube_univ (Q : Cube d) :
    normalizedVolume Q (cubeSet Q) Set.univ = 1 := by
  rw [normalizedVolume_univ, ENNReal.div_self (cube_volume_ne_zero Q) (cube_volume_ne_top Q)]

private theorem weightAverage_eq_normalizedVolume (w : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) :
    weightAverage w Q = ∫⁻ x, ENNReal.ofReal (w x) ∂normalizedVolume Q (cubeSet Q) :=
  (lintegral_normalizedVolume Q (cubeSet Q) _).symm

private theorem lintegral_rpow_le_rpow_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : μ Set.univ = 1) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∫⁻ x, f x ^ r ∂μ) ≤ (∫⁻ x, f x ∂μ) ^ r := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (Real.HolderConjugate.inv_one_sub_inv hr0 hr1) (hf.pow_const r)
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simpa only [Pi.mul_apply, mul_one, ENNReal.rpow_rpow_inv hr0.ne', one_div, inv_inv,
    ENNReal.one_rpow, lintegral_one, hμ] using h

private theorem cube_product_le_a1Characteristic (hq : 1 < q) (hw : IsAp 1 w) (Q : Cube d) :
    weightAverage w Q * (weightAverage (dualWeight q w) Q) ^ (q - 1) ≤
      apCharacteristic 1 w := by
  have hcube := a1_cube_bound hw Q
  have hpow : 0 < q - 1 := sub_pos.mpr hq
  have havg : weightAverage (dualWeight q w) Q ≤ (cubeEssInf w Q) ^ (-(1 / (q - 1))) := by
    rw [weightAverage_eq_normalizedVolume, ← mul_one ((cubeEssInf w Q) ^ _),
      ← normalizedVolume_cube_univ Q, ← lintegral_const]
    apply lintegral_mono_ae
    apply ae_normalizedVolume
    filter_upwards [ae_cubeEssInf_le (w := w) Q, ae_restrict_of_ae hw.2.1.2.2] with x hx hxpos
    rw [ofReal_dual q hxpos, ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
    exact ENNReal.rpow_le_rpow hx (one_div_nonneg.mpr hpow.le)
  have hbound := ENNReal.rpow_le_rpow havg hpow.le
  rw [ENNReal.rpow_neg, ENNReal.inv_rpow, one_div,
    ENNReal.rpow_inv_rpow hpow.ne'] at hbound
  calc
    _ ≤ weightAverage w Q * (cubeEssInf w Q)⁻¹ := mul_le_mul_right hbound _
    _ = weightAverage w Q / cubeEssInf w Q := (div_eq_mul_inv _ _).symm
    _ ≤ _ := ENNReal.div_le_of_le_mul hcube

private theorem cube_product_mono (hp : 1 < p) (hpq : p < q) (hw : IsAp p w) (Q : Cube d) :
    weightAverage w Q * (weightAverage (dualWeight q w) Q) ^ (q - 1) ≤
      apCharacteristic p w := by
  have hq : 0 < q - 1 := sub_pos.mpr (hp.trans hpq)
  let r := (p - 1) / (q - 1)
  have hr0 : 0 < r := div_pos (sub_pos.mpr hp) hq
  have hr1 : r < 1 := (div_lt_one hq).mpr (sub_lt_sub_right hpq 1)
  have hexp : r * (q - 1) = p - 1 := div_mul_cancel₀ _ hq.ne'
  let μ := normalizedVolume Q (cubeSet Q)
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => ENNReal.ofReal (dualWeight p w x)
  have hf : AEMeasurable f μ :=
    (hw.isWeight_dualWeight hp).2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict.smul_measure _
  have hfun : (fun x => ENNReal.ofReal (dualWeight q w x)) =ᵐ[μ] (fun x => f x ^ r) := by
    have hpow : -(1 / (p - 1)) * r = -(1 / (q - 1)) := by
      dsimp [r]
      field_simp [(sub_pos.mpr hp).ne', hq.ne']
    filter_upwards [ae_normalizedVolume (Q := Q) (ae_restrict_of_ae (s := cubeSet Q) hw.2.1.2.2)]
      with x hx
    change ENNReal.ofReal (dualWeight q w x) = (ENNReal.ofReal (dualWeight p w x)) ^ r
    rw [ofReal_dual q hx, ofReal_dual p hx, ← ENNReal.rpow_mul, hpow]
  have havg : weightAverage (dualWeight q w) Q ≤ (weightAverage (dualWeight p w) Q) ^ r := by
    rw [weightAverage_eq_normalizedVolume (dualWeight q w),
      weightAverage_eq_normalizedVolume (dualWeight p w), lintegral_congr_ae hfun]
    exact lintegral_rpow_le_rpow_lintegral (normalizedVolume_cube_univ Q) hf hr0 hr1
  have h := ENNReal.rpow_le_rpow havg hq.le
  rw [← ENNReal.rpow_mul, hexp] at h
  exact (mul_le_mul_right h _).trans (cube_product_le_characteristic hp.ne' w Q)

/-- The Muckenhoupt classes increase with the exponent. -/
theorem IsAp.mono (hpq : p ≤ q) (hw : IsAp p w) : IsAp q w := by
  rcases hpq.eq_or_lt with rfl | hpq
  · exact hw
  have hq := hw.1.trans_lt hpq
  refine ⟨hq.le, hw.2.1, lt_of_le_of_lt ?_ hw.2.2⟩
  rw [apCharacteristic, ite_eq_right hq.ne', iSup_le_iff]
  intro Q
  rcases hw.1.eq_or_lt with rfl | hp
  · exact cube_product_le_a1Characteristic hq hw Q
  · exact cube_product_mono hp hpq hw Q

end AN06.Weighted
