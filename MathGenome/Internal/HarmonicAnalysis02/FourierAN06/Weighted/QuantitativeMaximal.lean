import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.Maximal
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace AN06.Weighted

open AN06.Geometry

open private stoppingScale one_lt_stoppingScale stoppingLoss exists_pos_rpow_mul_lt_one
  weightAverage_rpow_le from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.ReverseHolder
open private cube_product_le_characteristic
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SubsetsDoublingDuality
open private weakConstant strongMomentConstant cubeMaximal_moment_le eLpNorm_rpow_eq_moment
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.Maximal

private theorem reverseHolder_uniform {d : ℕ} (p : ℝ) {B : ℝ≥0∞} (hB : B < ⊤) :
    ∃ (r : ℝ) (C : ℝ≥0∞), 1 < r ∧ C < ⊤ ∧
      ∀ (w : EuclideanSpace ℝ (Fin d) → ℝ), IsAp p w → apCharacteristic p w ≤ B →
        ∀ Q : Cube d, (weightAverage (fun x => w x ^ r) Q) ^ (1 / r) ≤
          C * weightAverage w Q := by
  let A := stoppingScale d
  let loss : ℝ≥0∞ := (B + 1)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ p
  let ρ : ℝ≥0∞ := 1 - loss
  have hloss : 0 < loss := ENNReal.mul_pos
    (ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨hB.ne, ENNReal.one_ne_top⟩))
    (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have hρ : ρ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hloss.ne'
  obtain ⟨ε, hε, hrate⟩ := exists_pos_rpow_mul_lt_one (one_lt_stoppingScale d) hρ
  let r : ℝ := 1 + ε
  have hr : 1 < r := lt_add_of_pos_right _ hε
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hinv : 0 ≤ 1 / r := one_div_nonneg.mpr hrpos.le
  let D : ℝ≥0∞ := 1 + (A : ℝ≥0∞) ^ ε *
    ∑' k : ℕ, ((A : ℝ≥0∞) ^ ε * ρ) ^ k
  have hD : D < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hε.le ENNReal.coe_ne_top)
      (tsum_geometric_lt_top.mpr hrate)⟩
  refine ⟨r, D ^ (1 / r), hr, ENNReal.rpow_lt_top_of_nonneg hinv hD.ne, ?_⟩
  intro w hw hwB Q
  have hcontraction : 1 - stoppingLoss p w ≤ ρ := by
    apply tsub_le_tsub_left
    exact mul_le_mul_left (ENNReal.inv_le_inv.mpr (add_le_add_left hwB 1)) _
  have hseries :
      (∑' k : ℕ, ((A : ℝ≥0∞) ^ ε * (1 - stoppingLoss p w)) ^ k) ≤
        ∑' k : ℕ, ((A : ℝ≥0∞) ^ ε * ρ) ^ k :=
    ENNReal.tsum_le_tsum fun k => pow_le_pow_left' (mul_le_mul_right hcontraction _) k
  have hmoment : weightAverage (fun x => w x ^ r) Q ≤ D * weightAverage w Q ^ r :=
    (weightAverage_rpow_le hw Q hε).trans
      (mul_le_mul_left (add_le_add_right (mul_le_mul_right hseries _) 1) _)
  have h := ENNReal.rpow_le_rpow hmoment hinv
  rw [ENNReal.mul_rpow_of_nonneg _ _ hinv, one_div r, ENNReal.rpow_rpow_inv hrpos.ne'] at h
  simpa only [one_div] using h

private theorem dual_power_cube_average {d : ℕ} {p q r : ℝ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsWeight w) (hp : 1 < p) (hr : 1 < r) (hq : q - 1 = (p - 1) / r)
    (Q : Cube d) :
    weightAverage (dualWeight q w) Q = weightAverage (fun x => dualWeight p w x ^ r) Q := by
  have he : -(1 / (q - 1)) = -(1 / (p - 1)) * r := by
    rw [hq]
    field_simp [ne_of_gt (sub_pos.mpr hp), ne_of_gt (zero_lt_one.trans hr)]
  unfold weightAverage
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hw.2.2] with x hx
  simp only [dualWeight, ← Real.rpow_mul hx.le, he]

private theorem open_property_uniform {d : ℕ} {p : ℝ} (hp : 1 < p) {B : ℝ≥0∞}
    (hB : B < ⊤) :
    ∃ (q : ℝ) (L : ℝ≥0∞), 1 < q ∧ q < p ∧ L < ⊤ ∧
      ∀ (w : EuclideanSpace ℝ (Fin d) → ℝ), IsAp p w → apCharacteristic p w ≤ B →
        IsAp q w ∧ apCharacteristic q w ≤ L := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  have hBp : B ^ (1 / (p - 1)) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp_sub.le) hB.ne
  obtain ⟨r, C, hr, hC, hRH⟩ := reverseHolder_uniform (d := d) (holderConjugate p) hBp
  let q := 1 + (p - 1) / r
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hq : 1 < q := lt_add_of_pos_right 1 (div_pos hp_sub hrpos)
  have hqp : q < p := by
    have hdiv := (div_lt_iff₀ hrpos).mpr (lt_mul_of_one_lt_right hp_sub hr)
    change 1 + (p - 1) / r < p
    linarith
  have hq_sub : q - 1 = (p - 1) / r := add_sub_cancel_left 1 _
  let L := C ^ (p - 1) * B
  have hL : L < ⊤ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hp_sub.le hC.ne) hB
  refine ⟨q, L, hq, hqp, hL, ?_⟩
  intro w hw hwB
  obtain ⟨hdual, hdualChar⟩ := hw.duality hp
  have hdualB : apCharacteristic (holderConjugate p) (dualWeight p w) ≤ B ^ (1 / (p - 1)) := by
    rw [hdualChar]
    exact ENNReal.rpow_le_rpow hwB (one_div_nonneg.mpr hp_sub.le)
  have hbound : apCharacteristic q w ≤ L := by
    rw [apCharacteristic, ite_eq_right hq.ne', iSup_le_iff]
    intro Q
    have h := ENNReal.rpow_le_rpow (hRH (dualWeight p w) hdual hdualB Q) hp_sub.le
    have hexp : (1 / r) * (p - 1) = q - 1 := by
      rw [hq_sub, one_div, div_eq_mul_inv, mul_comm]
    rw [← ENNReal.rpow_mul, hexp, ENNReal.mul_rpow_of_nonneg _ _ hp_sub.le,
      ← dual_power_cube_average hw.2.1 hp hr hq_sub Q] at h
    calc
      _ ≤ weightAverage w Q * (C ^ (p - 1) * weightAverage (dualWeight p w) Q ^ (p - 1)) :=
        mul_le_mul_right h _
      _ = C ^ (p - 1) * (weightAverage w Q * weightAverage (dualWeight p w) Q ^ (p - 1)) := by
        ac_rfl
      _ ≤ L :=
        mul_le_mul_right ((cube_product_le_characteristic hp.ne' w Q).trans hwB) _
  exact ⟨⟨hq.le, hw.2.1, hbound.trans_lt hL⟩, hbound⟩

/-- The L^p(w) norm of the uncentered cube maximal operator is uniformly bounded
in terms of the dimension, the exponent, and a finite bound for the A_p characteristic. -/
theorem cubeMaximal_quantitative_bound {d : ℕ} (_hd : 0 < d) {p : ℝ} (hp : 1 < p)
    (B : ℝ≥0) (_hB : 1 ≤ B) :
    ∃ C : ℝ≥0, 1 ≤ C ∧
      ∀ (w : EuclideanSpace ℝ (Fin d) → ℝ), IsAp p w →
        apCharacteristic p w ≤ (B : ℝ≥0∞) →
        ∀ f : EuclideanSpace ℝ (Fin d) → ℂ,
          MemLp f (ENNReal.ofReal p) (weightMeasure w) →
          weightedLpNorm p w (cubeMaximal f) ≤ (C : ℝ≥0∞) * weightedLpNorm p w f := by
  obtain ⟨q, L, hq, hqp, hL, hopen⟩ :=
    open_property_uniform (d := d) hp (B := (B : ℝ≥0∞)) ENNReal.coe_lt_top
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  let W : ℝ≥0∞ := L * ENNReal.ofReal 3 ^ ((d : ℝ) * q) * L
  let D : ℝ≥0∞ := ENNReal.ofReal 2 ^ p *
    (ENNReal.ofReal p * (W * (ENNReal.ofReal (p - q))⁻¹))
  have hW : W < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hL
    (ENNReal.rpow_lt_top_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hq0.le)
      ENNReal.ofReal_ne_top)) hL
  have hD : D < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hW
        (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hqp)))))
  let K : ℝ≥0∞ := max 1 (D ^ (1 / p))
  have hK : K < ⊤ := max_lt ENNReal.one_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) hD.ne)
  have hcoe : (K.toNNReal : ℝ≥0∞) = K := ENNReal.coe_toNNReal hK.ne
  refine ⟨K.toNNReal, ENNReal.coe_le_coe.mp ?_, ?_⟩
  · rw [ENNReal.coe_one, hcoe]
    exact le_max_left _ _
  intro w hw hwB f hf
  obtain ⟨hwq, hwL⟩ := hopen w hw hwB
  have hWC : weakConstant q w ≤ W :=
    mul_le_mul' (mul_le_mul_left hwL _) hwL
  have hDC : strongMomentConstant p q w ≤ D :=
    mul_le_mul_right (mul_le_mul_right (mul_le_mul_left hWC _) _) _
  have hm := (measurable_cubeMaximal (hw.locallyIntegrable hf)).aestronglyMeasurable
    (μ := weightMeasure w)
  have hnorm : weightedLpNorm p w (cubeMaximal f) ≤ D ^ (1 / p) * weightedLpNorm p w f := by
    unfold weightedLpNorm
    apply (ENNReal.rpow_le_rpow_iff hp0).mp
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, one_div, ENNReal.rpow_inv_rpow hp0.ne',
      eLpNorm_rpow_eq_moment hm hp0, eLpNorm_rpow_eq_moment hf.aestronglyMeasurable hp0]
    exact (cubeMaximal_moment_le hw hwq hqp hf).trans (mul_le_mul_left hDC _)
  rw [hcoe]
  exact hnorm.trans (mul_le_mul_left (le_max_right _ _) _)

end AN06.Weighted
