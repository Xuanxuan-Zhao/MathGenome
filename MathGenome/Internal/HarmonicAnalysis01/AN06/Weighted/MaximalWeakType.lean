import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeCovering
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SubsetsDoublingDuality
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.Regular

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace AN06.Weighted

open AN06.Geometry

open private cube_mem_nhds_center from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.Muckenhoupt
open private weight_cube_ne_zero cube_product_le_characteristic
  a1_cube_bound ofReal_dual normalizedVolume lintegral_normalizedVolume
  ae_normalizedVolume ae_cubeEssInf_le from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SubsetsDoublingDuality

variable {d : ℕ} {p : ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℂ}

private theorem aestronglyMeasurable_volume (hw : IsWeight w)
    (hf : AEStronglyMeasurable f (weightMeasure w)) : AEStronglyMeasurable f volume := by
  obtain ⟨g, hg, heq⟩ := hf
  exact ⟨g, hg, hw.ae_weightMeasure_eq ▸ heq⟩

private theorem setLIntegral_weighted (hw : IsWeight w)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : AEMeasurable g volume)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    ∫⁻ x in s, g x ∂weightMeasure w = ∫⁻ x in s, ENNReal.ofReal (w x) * g x := by
  exact setLIntegral_withDensity_eq_lintegral_mul₀
    hw.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal hg hs

private theorem absAverage_rpow_le_holder (hp : 1 < p) (hw : IsWeight w)
    (hf : AEStronglyMeasurable f volume) (Q : Cube d) :
    absAverage f Q ^ p ≤
      ((∫⁻ x in cubeSet Q, ‖f x‖ₑ ^ p ∂weightMeasure w) / volume (cubeSet Q)) *
        weightAverage (dualWeight p w) Q ^ (p - 1) := by
  let μ := normalizedVolume Q (cubeSet Q)
  let density : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => ENNReal.ofReal (w x)
  let a : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => ‖f x‖ₑ * density x ^ (1 / p)
  let b : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => density x ^ (-(1 / p))
  have hc : p.HolderConjugate (holderConjugate p) := Real.HolderConjugate.conjExponent hp
  have hm : AEMeasurable density μ :=
    hw.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict.smul_measure _
  have hnorm : AEMeasurable (fun x => ‖f x‖ₑ) μ :=
    hf.enorm.restrict.smul_measure _
  have hpos : ∀ᵐ x ∂μ, 0 < w x :=
    ae_normalizedVolume (Q := Q) (ae_restrict_of_ae hw.2.2)
  have hab : (fun x => a x * b x) =ᵐ[μ] fun x => ‖f x‖ₑ := by
    filter_upwards [hpos] with x hx
    dsimp [a, b]
    rw [mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top,
      add_neg_cancel, ENNReal.rpow_zero, mul_one]
  have ha : (fun x => a x ^ p) = fun x => density x * ‖f x‖ₑ ^ p := by
    funext x
    dsimp [a]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hc.nonneg, one_div,
      ENNReal.rpow_inv_rpow hc.ne_zero, mul_comm]
  have hb : (fun x => b x ^ holderConjugate p) =ᵐ[μ]
      fun x => ENNReal.ofReal (dualWeight p w x) := by
    have hsub := hc.sub_one_mul_conj
    change (p - 1) * holderConjugate p = p at hsub
    have hexp : -(1 / p) * holderConjugate p = -(1 / (p - 1)) := by
      field_simp [hc.ne_zero, hc.sub_one_ne_zero]
      linear_combination -hsub
    filter_upwards [hpos] with x hx
    dsimp [b, density]
    rw [← ENNReal.rpow_mul, hexp, ofReal_dual p hx]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc
    (hnorm.mul (hm.pow_const (1 / p)) : AEMeasurable a μ)
    (hm.pow_const (-(1 / p)) : AEMeasurable b μ)
  change (∫⁻ x, a x * b x ∂μ) ≤
    (∫⁻ x, a x ^ p ∂μ) ^ (1 / p) *
      (∫⁻ x, b x ^ holderConjugate p ∂μ) ^ (1 / holderConjugate p) at h
  rw [lintegral_congr_ae hab, ha, lintegral_congr_ae hb] at h
  have hpower := ENNReal.rpow_le_rpow h hc.nonneg
  have hdiv : 1 / holderConjugate p * p = p - 1 := by
    rw [one_div, inv_mul_eq_div, hc.div_conj_eq_sub_one]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hc.nonneg, one_div p,
    ENNReal.rpow_inv_rpow hc.ne_zero, ← ENNReal.rpow_mul, hdiv] at hpower
  simp only [μ, lintegral_normalizedVolume] at hpower
  rw [setLIntegral_weighted hw (hf.enorm.pow_const p) (measurableSet_cubeSet Q)]
  exact hpower

/-- The cube average estimate prior to taking a superlevel threshold. -/
theorem IsAp.absAverage_rpow_mul_weight (hw : IsAp p w)
    (hf : AEStronglyMeasurable f volume) (Q : Cube d) :
    absAverage f Q ^ p * weightMeasure w (cubeSet Q) ≤
      apCharacteristic p w * ∫⁻ x in cubeSet Q, ‖f x‖ₑ ^ p ∂weightMeasure w := by
  rcases hw.1.eq_or_lt with rfl | hp
  · have hlow :
        cubeEssInf w Q * (∫⁻ x in cubeSet Q, ‖f x‖ₑ) ≤
          ∫⁻ x in cubeSet Q, ‖f x‖ₑ ∂weightMeasure w := by
      rw [setLIntegral_weighted hw.2.1 hf.enorm (measurableSet_cubeSet Q),
        ← lintegral_const_mul'' _ hf.enorm.restrict]
      apply lintegral_mono_ae
      filter_upwards [ae_cubeEssInf_le (w := w) Q] with x hx
      exact mul_le_mul_left hx _
    simp only [ENNReal.rpow_one]
    rw [absAverage, div_eq_mul_inv, mul_assoc, mul_comm (volume (cubeSet Q))⁻¹,
      ← div_eq_mul_inv, ← weightAverage_eq_measure_div]
    calc
      _ ≤ (∫⁻ x in cubeSet Q, ‖f x‖ₑ) * (apCharacteristic 1 w * cubeEssInf w Q) :=
        mul_le_mul_right (a1_cube_bound hw Q) _
      _ = apCharacteristic 1 w * (cubeEssInf w Q * (∫⁻ x in cubeSet Q, ‖f x‖ₑ)) := by
        ac_rfl
      _ ≤ _ := mul_le_mul_right hlow _
  · calc
      _ ≤ (((∫⁻ x in cubeSet Q, ‖f x‖ₑ ^ p ∂weightMeasure w) / volume (cubeSet Q)) *
          weightAverage (dualWeight p w) Q ^ (p - 1)) * weightMeasure w (cubeSet Q) :=
        mul_le_mul_left (absAverage_rpow_le_holder hp hw.2.1 hf Q) _
      _ = (weightAverage w Q * weightAverage (dualWeight p w) Q ^ (p - 1)) *
          (∫⁻ x in cubeSet Q, ‖f x‖ₑ ^ p ∂weightMeasure w) := by
        rw [weightAverage_eq_measure_div w Q]
        simp only [div_eq_mul_inv]
        ac_rfl
      _ ≤ _ := mul_le_mul_left (cube_product_le_characteristic hp.ne' w Q) _

private theorem lintegral_weighted_rpow_lt_top (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w)) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂weightMeasure w) < ⊤ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf.eLpNorm_lt_top

/-- Weighted Lp functions for an Ap weight are locally Lebesgue integrable. -/
theorem IsAp.locallyIntegrable (hw : IsAp p w)
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w)) : LocallyIntegrable f volume := by
  have hp : 0 < p := zero_lt_one.trans_le hw.1
  have hm := aestronglyMeasurable_volume hw.2.1 hf.aestronglyMeasurable
  have hI := lintegral_weighted_rpow_lt_top hp hf
  intro x
  let Q : Cube d := (x, ⟨1, zero_lt_one⟩)
  refine ⟨cubeSet Q, cube_mem_nhds_center Q, hm.restrict, ?_⟩
  have hbound := hw.absAverage_rpow_mul_weight hm Q
  have hfinite : absAverage f Q < ⊤ := by
    apply (ENNReal.rpow_lt_top_iff_of_pos hp).mp
    by_contra! htop
    rw [top_unique htop, ENNReal.top_mul (weight_cube_ne_zero hw.2.1 Q)] at hbound
    exact (lt_irrefl ⊤) (hbound.trans_lt (ENNReal.mul_lt_top hw.2.2
      (setLIntegral_le_lintegral _ _ |>.trans_lt hI)))
  change (∫⁻ y in cubeSet Q, ‖f y‖ₑ) < ⊤
  by_contra! htop
  rw [absAverage, top_unique htop, ENNReal.top_div_of_lt_top
    (isCompact_cubeSet Q).measure_lt_top] at hfinite
  exact (lt_irrefl ⊤) hfinite

private theorem weightMeasure_finiteOnCompacts (hw : IsWeight w) :
    IsFiniteMeasureOnCompacts (weightMeasure w) where
  lt_top_of_isCompact {K} hK := by
    rw [weightMeasure_apply]
    exact (lintegral_ofReal_le_lintegral_enorm w).trans_lt
      (hw.2.1.integrableOn_isCompact hK).2

/-- Weighted weak type for the uncentered cube maximal operator, including p = 1. -/
theorem IsAp.cubeMaximal_weak_type (hw : IsAp p w)
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w)) (t : ℝ) (ht : 0 < t) :
    weightMeasure w {x | ENNReal.ofReal t < cubeMaximal f x} ≤
      (apCharacteristic p w * ENNReal.ofReal 3 ^ ((d : ℝ) * p) *
        apCharacteristic p w) * ENNReal.ofReal t ^ (-p) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂weightMeasure w := by
  let μ := weightMeasure w
  let a := ENNReal.ofReal t
  let C := apCharacteristic p w
  let D := C * ENNReal.ofReal 3 ^ ((d : ℝ) * p)
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ p
  let U := {x | a < cubeMaximal f x}
  let : IsFiniteMeasureOnCompacts μ := weightMeasure_finiteOnCompacts hw.2.1
  have hp : 0 ≤ p := zero_le_one.trans hw.1
  have hfvol := hw.locallyIntegrable hf
  have hU : IsOpen U := isOpen_cubeMaximal_superlevel hfvol a
  have ha : 0 < a := ENNReal.ofReal_pos.mpr ht
  have hap : 0 < a ^ p := ENNReal.rpow_pos ha ENNReal.ofReal_ne_top
  have hapt : a ^ p < ⊤ := ENNReal.rpow_lt_top_of_nonneg hp ENNReal.ofReal_ne_top
  have hsmall (Q : Cube d) (hQ : a < absAverage f Q) :
      μ (cubeSet Q) ≤ (C * a ^ (-p)) * ∫⁻ x in cubeSet Q, g x ∂μ := by
    have h := (mul_le_mul_left (ENNReal.rpow_le_rpow hQ.le hp) (μ (cubeSet Q))).trans
      (hw.absAverage_rpow_mul_weight hfvol.aestronglyMeasurable Q)
    have hdiv : μ (cubeSet Q) ≤ (C * ∫⁻ x in cubeSet Q, g x ∂μ) / a ^ p :=
      (ENNReal.le_div_iff_mul_le (Or.inl hap.ne') (Or.inl hapt.ne)).mpr
        ((mul_comm _ _).le.trans h)
    rw [ENNReal.div_eq_inv_mul, ← ENNReal.rpow_neg] at hdiv
    exact hdiv.trans_eq (by ac_rfl)
  change μ U ≤ (D * C) * a ^ (-p) * ∫⁻ x, g x ∂μ
  rw [hU.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨s, hs, hcover⟩ := exists_finite_cube_cover_of_compact hfvol a hK hKU
  obtain ⟨r, hrs, hdisj, htriples⟩ := exists_disjoint_cube_triple_cover
    (fun Q : Cube d => Q) s
  let tripled (Q : Cube d) := cubeSet (cubeDilate 3 (by norm_num) Q)
  have hKr : K ⊆ ⋃ Q ∈ r, tripled Q := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp (hcover hx)
    obtain ⟨R, hR, hQR⟩ := htriples Q hQ
    have hxQ' : x ∈ cubeSet Q := fun i => (hxQ i).le
    exact Set.mem_iUnion₂.mpr ⟨R, hR, hQR hxQ'⟩
  calc
    μ K ≤ μ (⋃ Q ∈ r, tripled Q) := measure_mono hKr
    _ ≤ ∑ Q ∈ r, μ (tripled Q) := measure_biUnion_finset_le r tripled
    _ ≤ ∑ Q ∈ r, D * μ (cubeSet Q) :=
      Finset.sum_le_sum fun Q _ => hw.doubling Q (t := 3) (by norm_num)
    _ ≤ ∑ Q ∈ r, ((D * C) * a ^ (-p)) * ∫⁻ x in cubeSet Q, g x ∂μ := by
      refine Finset.sum_le_sum fun Q hQ => ?_
      exact (mul_le_mul_right (hsmall Q (hs Q (hrs hQ))) D).trans_eq (by ac_rfl)
    _ = ((D * C) * a ^ (-p)) * ∫⁻ x in ⋃ Q ∈ r, cubeSet Q, g x ∂μ := by
      rw [lintegral_biUnion_finset hdisj (fun Q _ => measurableSet_cubeSet Q), Finset.mul_sum]
    _ ≤ ((D * C) * a ^ (-p)) * ∫⁻ x, g x ∂μ :=
      mul_le_mul_right (setLIntegral_le_lintegral _ _) _

end AN06.Weighted
