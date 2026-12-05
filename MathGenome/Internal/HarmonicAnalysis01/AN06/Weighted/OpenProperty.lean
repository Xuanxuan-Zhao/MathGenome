import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.ReverseHolder
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.OpenProperty
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped ENNReal NNReal

namespace AN06.Weighted

open AN06.Geometry

open private normalizedVolume normalizedVolume_univ lintegral_normalizedVolume
  lintegral_weight_normalizedVolume
  cube_volume_ne_zero cube_volume_ne_top weight_cube_ne_zero weight_cube_ne_top
  cube_product_le_characteristic from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SubsetsDoublingDuality

variable {d : ℕ} {p : ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem normalized_weight_subset_le (hw : IsWeight w) {r : ℝ} (hr : 1 < r)
    (Q : Cube d) {E : Set (EuclideanSpace ℝ (Fin d))} (hEQ : E ⊆ cubeSet Q) :
    weightMeasure w E / volume (cubeSet Q) ≤
      (weightAverage (fun x => w x ^ r) Q) ^ (1 / r) *
        (volume E / volume (cubeSet Q)) ^ (1 - 1 / r) := by
  let μ := normalizedVolume Q E
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => ENNReal.ofReal (w x)
  have hc : r.HolderConjugate (holderConjugate r) := Real.HolderConjugate.conjExponent hr
  have hf : AEMeasurable f μ :=
    hw.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict.smul_measure _
  have hpower : (fun x => f x ^ r) =ᵐ[μ] fun x => ENNReal.ofReal (w x ^ r) := by
    have hpos : ∀ᵐ x ∂μ, 0 < w x :=
      Measure.ae_smul_measure (ae_restrict_of_ae (s := E) hw.2.2) _
    exact hpos.mono fun _ hx => ENNReal.ofReal_rpow_of_pos hx
  have hmoment : (∫⁻ x, f x ^ r ∂μ) ≤ weightAverage (fun x => w x ^ r) Q := by
    rw [lintegral_congr_ae hpower]
    change (∫⁻ x, ENNReal.ofReal (w x ^ r) ∂normalizedVolume Q E) ≤ _
    rw [lintegral_normalizedVolume, weightAverage]
    exact ENNReal.div_le_div_right (lintegral_mono_set hEQ) _
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one] at h
  change (∫⁻ x, ENNReal.ofReal (w x) ∂normalizedVolume Q E) ≤
    (∫⁻ x, f x ^ r ∂μ) ^ (1 / r) * normalizedVolume Q E Set.univ ^ (1 / holderConjugate r) at h
  rw [lintegral_weight_normalizedVolume, normalizedVolume_univ, one_div (holderConjugate r),
    ← hc.one_sub_inv, ← one_div] at h
  exact h.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hmoment (one_div_nonneg.mpr hc.nonneg)) _)

/-- The reverse Hölder constant and exponent also give uniform upper control of subsets. -/
theorem IsAp.reverseHolder_with_subset_bound (hw : IsAp p w) :
    ∃ (r : ℝ) (C : ℝ≥0), 1 < r ∧
      (∀ Q : Cube d, (weightAverage (fun x => w x ^ r) Q) ^ (1 / r) ≤
        (C : ℝ≥0∞) * weightAverage w Q) ∧
      (∀ (Q : Cube d) {E : Set (EuclideanSpace ℝ (Fin d))},
        MeasurableSet E → E ⊆ cubeSet Q →
        weightMeasure w E / weightMeasure w (cubeSet Q) ≤
          (C : ℝ≥0∞) * (volume E / volume (cubeSet Q)) ^ (1 - 1 / r)) := by
  obtain ⟨r, C, hr, hRH⟩ := hw.reverseHolder
  refine ⟨r, C, hr, hRH, fun Q E _ hEQ => ?_⟩
  have h := (normalized_weight_subset_le hw.2.1 hr Q hEQ).trans
    (mul_le_mul_left (hRH Q) _)
  apply (ENNReal.div_le_iff_le_mul (Or.inl (weight_cube_ne_zero hw.2.1 Q))
    (Or.inl (weight_cube_ne_top hw.2.1 Q))).mpr
  rw [weightAverage_eq_measure_div] at h
  have hclear := (ENNReal.div_le_iff_le_mul (Or.inl (cube_volume_ne_zero Q))
    (Or.inl (cube_volume_ne_top Q))).mp h
  rwa [mul_right_comm ((C : ℝ≥0∞) * _), mul_assoc (C : ℝ≥0∞),
    ENNReal.div_mul_cancel (cube_volume_ne_zero Q) (cube_volume_ne_top Q),
    mul_right_comm (C : ℝ≥0∞)] at hclear

/-- An A_p weight for p > 1 belongs to A_q for some exponent strictly between 1 and p. -/
theorem IsAp.open_property (hp : 1 < p) (hw : IsAp p w) :
    ∃ q : ℝ, 1 < q ∧ q < p ∧ IsAp q w := by
  obtain ⟨r, C, hr, hRH⟩ := (hw.duality hp).1.reverseHolder
  let q := 1 + (p - 1) / r
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  have hq : 1 < q := lt_add_of_pos_right 1 (div_pos hp_sub hrpos)
  have hqp : q < p := by
    have hdiv : (p - 1) / r < p - 1 :=
      (div_lt_iff₀ hrpos).mpr (lt_mul_of_one_lt_right hp_sub hr)
    dsimp [q]
    linarith
  have hq_sub : q - 1 = (p - 1) / r := add_sub_cancel_left 1 _
  have hdual : dualWeight q w =ᵐ[volume] fun x => dualWeight p w x ^ r := by
    have he : -(1 / (q - 1)) = -(1 / (p - 1)) * r := by
      rw [hq_sub]
      field_simp [hp_sub.ne', hrpos.ne']
    filter_upwards [hw.2.1.2.2] with x hx
    simp only [dualWeight, ← Real.rpow_mul hx.le, he]
  have havg (Q : Cube d) :
      weightAverage (dualWeight q w) Q =
        weightAverage (fun x => dualWeight p w x ^ r) Q := by
    unfold weightAverage
    rw [lintegral_congr_ae ((ae_restrict_of_ae hdual).mono fun x hx => congrArg ENNReal.ofReal hx)]
  let D : ℝ≥0∞ := (C : ℝ≥0∞) ^ (p - 1)
  refine ⟨q, hq, hqp, hq.le, hw.2.1, lt_of_le_of_lt (b := D * apCharacteristic p w) ?_ ?_⟩
  · rw [apCharacteristic, ite_eq_right hq.ne', iSup_le_iff]
    intro Q
    have h := ENNReal.rpow_le_rpow (hRH Q) hp_sub.le
    have he : (1 / r) * (p - 1) = q - 1 := by rw [hq_sub, one_div, div_eq_mul_inv, mul_comm]
    rw [← ENNReal.rpow_mul, he, ENNReal.mul_rpow_of_nonneg _ _ hp_sub.le, ← havg Q] at h
    calc
      weightAverage w Q * weightAverage (dualWeight q w) Q ^ (q - 1) ≤
          weightAverage w Q * (D * weightAverage (dualWeight p w) Q ^ (p - 1)) :=
        mul_le_mul_right h _
      _ = D * (weightAverage w Q * weightAverage (dualWeight p w) Q ^ (p - 1)) := by ac_rfl
      _ ≤ D * apCharacteristic p w :=
        mul_le_mul_right (cube_product_le_characteristic hp.ne' w Q) _
  · exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp_sub.le ENNReal.coe_ne_top) hw.2.2

end AN06.Weighted
