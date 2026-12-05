import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Weighted.JonesFactorization
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.MaximalMajorants
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.QuantitativeMaximal
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace FourierAN06.Weighted

open AN06.Geometry AN06.Weighted Specs.FourierAN06.Weighted

open private normalizedVolume lintegral_normalizedVolume a1_cube_bound ae_cubeEssInf_le cube_volume_ne_zero
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SubsetsDoublingDuality

open private cube_mem_nhds_center
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.Muckenhoupt

variable {d : ℕ}

local notation "Space" => EuclideanSpace ℝ

private theorem weightAverage_congr {f g : Space (Fin d) → ℝ} (h : f =ᵐ[volume] g) (Q : Cube d) :
    weightAverage f Q = weightAverage g Q := by
  unfold weightAverage
  rw [lintegral_congr_ae (ae_restrict_of_ae (h.mono fun _ hx => congrArg ENNReal.ofReal hx))]

private theorem isWeight_of_finite_averages {f : Space (Fin d) → ℝ} (hd : 0 < d)
    (hm : AEMeasurable f volume) (hp : ∀ᵐ x ∂volume, 0 < f x)
    (havg : ∀ Q : Cube d, weightAverage f Q < ⊤) : IsWeight f := by
  refine ⟨hd, fun x => ?_, hp⟩
  let Q : Cube d := (x, ⟨1, zero_lt_one⟩)
  refine ⟨cubeSet Q, cube_mem_nhds_center Q, hm.aestronglyMeasurable.restrict, ?_⟩
  change (∫⁻ y in cubeSet Q, ‖f y‖ₑ) < ⊤
  rw [lintegral_congr_ae ((ae_restrict_of_ae hp).mono fun _ hx => Real.enorm_eq_ofReal hx.le)]
  by_contra! h
  have hQ := havg Q
  rw [weightAverage, top_unique h, ENNReal.top_div_of_lt_top
    (isCompact_cubeSet Q).measure_lt_top] at hQ
  exact (lt_irrefl _ hQ)

private theorem a1_finite {u : Space (Fin d) → ℝ} (hu : IsAp 1 u) : a1Characteristic u < ⊤ := by
  have h := hu.2.2
  rwa [apCharacteristic, ite_eq_left rfl] at h

private theorem a1_cube_average_le {u : Space (Fin d) → ℝ} (hu : IsAp 1 u) (Q : Cube d) :
    weightAverage u Q ≤ a1Characteristic u * cubeEssInf u Q := by
  have h := a1_cube_bound hu Q
  rwa [apCharacteristic, ite_eq_left rfl] at h

private theorem a1_cube_essInf_pos {u : Space (Fin d) → ℝ} (hu : IsAp 1 u) (Q : Cube d) :
    0 < cubeEssInf u Q := by
  by_contra! h
  have hbound := a1_cube_average_le hu Q
  rw [le_zero_iff.mp h, mul_zero] at hbound
  exact hu.2.1.weightAverage_pos Q |>.not_ge hbound

private theorem weightAverage_mul_rpow_le {u v : Space (Fin d) → ℝ} {r : ℝ} (hr : r ≤ 0)
    (hu : IsWeight u) (hv : IsWeight v) (Q : Cube d) :
    weightAverage (fun x => u x * v x ^ r) Q ≤
      weightAverage u Q * cubeEssInf v Q ^ r := by
  let μ := normalizedVolume Q (cubeSet Q)
  simp only [weightAverage, ← lintegral_normalizedVolume]
  change (∫⁻ x, ENNReal.ofReal (u x * v x ^ r) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (u x) ∂μ) * cubeEssInf v Q ^ r
  · have hm : AEMeasurable (fun x => ENNReal.ofReal (u x)) μ :=
      hu.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict.smul_measure _
    rw [← lintegral_mul_const'' _ hm]
    apply lintegral_mono_ae
    have h : ∀ᵐ x ∂volume.restrict (cubeSet Q),
        0 < u x ∧ 0 < v x ∧ cubeEssInf v Q ≤ ENNReal.ofReal (v x) :=
      (ae_restrict_of_ae hu.2.2).and ((ae_restrict_of_ae hv.2.2).and (ae_cubeEssInf_le Q))
    filter_upwards [Measure.ae_smul_measure h (volume (cubeSet Q))⁻¹] with x hx
    rw [ENNReal.ofReal_mul hx.1.le, ← ENNReal.ofReal_rpow_of_pos hx.2.1]
    have hle := ENNReal.rpow_le_rpow hx.2.2 (neg_nonneg.mpr hr)
    have hinv := ENNReal.inv_le_inv.mpr hle
    rw [← ENNReal.rpow_neg, ← ENNReal.rpow_neg, neg_neg] at hinv
    exact mul_le_mul_right hinv _

private theorem dual_factor_eq {p : ℝ} (hp : 1 < p) {u v : Space (Fin d) → ℝ}
    (hu : IsWeight u) (hv : IsWeight v) :
    dualWeight p (fun x => u x * v x ^ (1 - p)) =ᵐ[volume]
      fun x => v x * u x ^ (-(1 / (p - 1))) := by
  filter_upwards [hu.2.2, hv.2.2] with x hx hy
  have he : (1 - p) * (-(1 / (p - 1))) = 1 := by
    field_simp [sub_ne_zero.mpr hp.ne']
    ring
  rw [dualWeight, Real.mul_rpow hx.le (Real.rpow_nonneg hy.le _),
    ← Real.rpow_mul hy.le, he, Real.rpow_one, mul_comm]

theorem a1FactorProduct : A1FactorProduct := by
  intro d p u v hp hu hv
  change IsAp 1 u at hu
  change IsAp 1 v at hv
  let w : Space (Fin d) → ℝ := fun x => u x * v x ^ (1 - p)
  let r := p - 1
  have hr : 0 < r := sub_pos.mpr hp
  let A := a1Characteristic u
  let B := a1Characteristic v
  have h₁ (Q : Cube d) : weightAverage w Q ≤ weightAverage u Q * (cubeEssInf v Q) ^ (-r) := by
    simpa only [w, r, neg_sub] using
      weightAverage_mul_rpow_le (sub_nonpos.mpr hp.le) hu.2.1 hv.2.1 Q
  have h₂ (Q : Cube d) : weightAverage (dualWeight p w) Q ≤
      weightAverage v Q * (cubeEssInf u Q) ^ (-r⁻¹) := by
    rw [weightAverage_congr (dual_factor_eq hp hu.2.1 hv.2.1) Q]
    simpa only [r, one_div] using
      weightAverage_mul_rpow_le (neg_nonpos.mpr (inv_nonneg.mpr hr.le)) hv.2.1 hu.2.1 Q
  have hpos : ∀ᵐ x ∂volume, 0 < w x := by
    filter_upwards [hu.2.1.2.2, hv.2.1.2.2] with x hx hy
    exact mul_pos hx (Real.rpow_pos_of_pos hy _)
  have hw : IsWeight w := by
    apply isWeight_of_finite_averages hu.2.1.1
      (hu.2.1.2.1.aestronglyMeasurable.aemeasurable.mul
        (hv.2.1.2.1.aestronglyMeasurable.aemeasurable.pow_const _)) hpos
    intro Q
    exact (h₁ Q).trans_lt (ENNReal.mul_lt_top (hu.2.1.weightAverage_lt_top Q)
      (by
        rw [ENNReal.rpow_neg]
        exact ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos_of_nonneg (a1_cube_essInf_pos hv Q) hr.le)))
  have hbound : apCharacteristic p w ≤ A * B ^ r := by
    rw [apCharacteristic, ite_eq_right hp.ne', iSup_le_iff]
    intro Q
    let a := cubeEssInf u Q
    let b := cubeEssInf v Q
    have ha : a ≠ 0 := (a1_cube_essInf_pos hu Q).ne'
    have hb : b ≠ 0 := (a1_cube_essInf_pos hv Q).ne'
    have hat : a ≠ ⊤ := (cubeEssInf_lt_top u Q).ne
    have hbt : b ≠ ⊤ := (cubeEssInf_lt_top v Q).ne
    have hbr : b ^ r ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hb) hbt).ne'
    have hbrt : b ^ r ≠ ⊤ := ENNReal.rpow_lt_top_of_nonneg hr.le hbt |>.ne
    calc
      _ ≤ (weightAverage u Q * b ^ (-r)) * (weightAverage v Q * a ^ (-r⁻¹)) ^ r :=
        mul_le_mul' (h₁ Q) (ENNReal.rpow_le_rpow (h₂ Q) hr.le)
      _ ≤ (A * a * b ^ (-r)) * (B * b * a ^ (-r⁻¹)) ^ r :=
        mul_le_mul' (mul_le_mul_left (a1_cube_average_le hu Q) _)
          (ENNReal.rpow_le_rpow (mul_le_mul_left (a1_cube_average_le hv Q) _) hr.le)
      _ = (A * B ^ r) * (a * a⁻¹) * (b ^ r * (b ^ r)⁻¹) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
          ← ENNReal.rpow_mul, neg_mul, inv_mul_cancel₀ hr.ne', ENNReal.rpow_neg_one,
          ENNReal.rpow_neg]
        ac_rfl
      _ = A * B ^ r := by rw [ENNReal.mul_inv_cancel ha hat, ENNReal.mul_inv_cancel hbr hbrt,
        mul_one, mul_one]
  exact ⟨⟨hp.le, hw, hbound.trans_lt (ENNReal.mul_lt_top (a1_finite hu)
    (ENNReal.rpow_lt_top_of_nonneg hr.le (a1_finite hv).ne))⟩, hbound⟩

theorem a1GeometricMean : A1GeometricMean := by
  intro d θ u v hθ₀ hθ₁ hu hv
  change IsAp 1 u at hu
  change IsAp 1 v at hv
  let w : Space (Fin d) → ℝ := fun x => u x ^ (1 - θ) * v x ^ θ
  let r := 1 - θ
  have hr : 0 ≤ r := sub_nonneg.mpr hθ₁
  have hre : r + θ = 1 := sub_add_cancel 1 θ
  let A := a1Characteristic u
  let B := a1Characteristic v
  have hA : A ^ r * B ^ θ < ⊤ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hr (a1_finite hu).ne)
    (ENNReal.rpow_lt_top_of_nonneg hθ₀ (a1_finite hv).ne)
  have hpos : ∀ᵐ x ∂volume, 0 < w x := by
    filter_upwards [hu.2.1.2.2, hv.2.1.2.2] with x hx hy
    exact mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
  have hrep : (fun x => ENNReal.ofReal (w x)) =ᵐ[volume] fun x =>
      ENNReal.ofReal (u x) ^ r * ENNReal.ofReal (v x) ^ θ := by
    filter_upwards [hu.2.1.2.2, hv.2.1.2.2] with x hx hy
    change ENNReal.ofReal (u x ^ r * v x ^ θ) = _
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), ← ENNReal.ofReal_rpow_of_pos hx,
      ← ENNReal.ofReal_rpow_of_pos hy]
  have havg (Q : Cube d) :
      weightAverage w Q ≤ weightAverage u Q ^ r * weightAverage v Q ^ θ := by
    simp only [weightAverage, ← lintegral_normalizedVolume]
    let μ := normalizedVolume Q (cubeSet Q)
    change (∫⁻ x, ENNReal.ofReal (w x) ∂μ) ≤ _
    have hrepμ : (fun x => ENNReal.ofReal (w x)) =ᵐ[μ] fun x =>
        ENNReal.ofReal (u x) ^ r * ENNReal.ofReal (v x) ^ θ :=
      Measure.ae_smul_measure (ae_restrict_of_ae hrep) _
    rw [lintegral_congr_ae hrepμ]
    exact ENNReal.lintegral_mul_norm_pow_le
      (hu.2.1.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict.smul_measure _)
      (hv.2.1.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict.smul_measure _)
      hr hθ₀ hre
  have hw := isWeight_of_finite_averages hu.2.1.1
    ((hu.2.1.2.1.aestronglyMeasurable.aemeasurable.pow_const r).mul
      (hv.2.1.2.1.aestronglyMeasurable.aemeasurable.pow_const θ)) hpos
    (fun Q => (havg Q).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hr (hu.2.1.weightAverage_lt_top Q).ne)
      (ENNReal.rpow_lt_top_of_nonneg hθ₀ (hv.2.1.weightAverage_lt_top Q).ne)))
  have hbound : a1Characteristic w ≤ A ^ r * B ^ θ := by
    apply (a1Characteristic_le_iff w hw _ hA).mpr
    intro Q
    have hess : cubeEssInf u Q ^ r * cubeEssInf v Q ^ θ ≤ cubeEssInf w Q := by
      refine le_essInf_of_ae_le _ ?_ ?_
      swap
      · let : (ae (volume.restrict (cubeSet Q))).NeBot :=
          ae_restrict_neBot.mpr (cube_volume_ne_zero Q)
        exact isCoboundedUnder_ge_of_le _ (x := ⊤) fun _ => le_top
      filter_upwards [ae_cubeEssInf_le (w := u) Q, ae_cubeEssInf_le (w := v) Q,
        ae_restrict_of_ae (s := cubeSet Q) hrep] with x hx hy he
      rw [he]
      exact mul_le_mul' (ENNReal.rpow_le_rpow hx hr) (ENNReal.rpow_le_rpow hy hθ₀)
    calc
      weightAverage w Q ≤ weightAverage u Q ^ r * weightAverage v Q ^ θ := havg Q
      _ ≤ (A * cubeEssInf u Q) ^ r * (B * cubeEssInf v Q) ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow (a1_cube_average_le hu Q) hr)
          (ENNReal.rpow_le_rpow (a1_cube_average_le hv Q) hθ₀)
      _ = (A ^ r * B ^ θ) * (cubeEssInf u Q ^ r * cubeEssInf v Q ^ θ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ENNReal.mul_rpow_of_nonneg _ _ hθ₀]
        ac_rfl
      _ ≤ (A ^ r * B ^ θ) * cubeEssInf w Q := mul_le_mul_right hess _
  change IsAp 1 w ∧ a1Characteristic w ≤ A ^ r * B ^ θ
  exact ⟨⟨le_rfl, hw, by rw [apCharacteristic, ite_eq_left rfl]; exact hbound.trans_lt hA⟩,
    hbound⟩


/-- The power map between the nonnegative cones for a weight and its dual. -/
private noncomputable def dualCone (p : ℝ) (w : Space (Fin d) → ℝ)
    (f : Space (Fin d) → ℝ≥0∞) (x : Space (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (w x) * f x ^ (p - 1)

private theorem dualCone_mono {p : ℝ} (hp : 1 < p) (w : Space (Fin d) → ℝ)
    {f g : Space (Fin d) → ℝ≥0∞} {x : Space (Fin d)} (h : f x ≤ g x) :
    dualCone p w f x ≤ dualCone p w g x :=
  mul_le_mul_right (ENNReal.rpow_le_rpow h (sub_nonneg.mpr hp.le)) _

private theorem dualCone_scale {p : ℝ} (hp : 1 < p) (w : Space (Fin d) → ℝ)
    (a : ℝ≥0∞) (f : Space (Fin d) → ℝ≥0∞) :
    dualCone p w (fun x => a * f x) = fun x => a ^ (p - 1) * dualCone p w f x := by
  funext x
  rw [dualCone, dualCone, ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hp.le)]
  ac_rfl

private theorem dualCone_iSup {p : ℝ} (hp : 1 < p) (w : Space (Fin d) → ℝ)
    (f : ℕ → Space (Fin d) → ℝ≥0∞) :
    dualCone p w (fun x => ⨆ n, f n x) = fun x => ⨆ n, dualCone p w (f n) x := by
  funext x
  change ENNReal.ofReal (w x) * ENNReal.orderIsoRpow _ (sub_pos.mpr hp) (⨆ n, f n x) =
    ⨆ n, ENNReal.ofReal (w x) * ENNReal.orderIsoRpow _ (sub_pos.mpr hp) (f n x)
  rw [OrderIso.map_iSup, ENNReal.mul_iSup]

private theorem aeMeasurable_of_ae_eq {Y : Type*} [MeasurableSpace Y]
    {μ ν : Measure (Space (Fin d))} (h : ae μ = ae ν) {f : Space (Fin d) → Y}
    (hf : AEMeasurable f μ) : AEMeasurable f ν := by
  obtain ⟨g, hg, heq⟩ := hf
  exact ⟨g, hg, h ▸ heq⟩

private theorem dualCone_norm {p q : ℝ} (hc : p.HolderConjugate q)
    {w z : Space (Fin d) → ℝ} (hw : IsWeight w) (hz : IsWeight z)
    (hcoeff : ∀ᵐ x ∂volume, ENNReal.ofReal (z x) * ENNReal.ofReal (w x) ^ (q - 1) = 1)
    {f : Space (Fin d) → ℝ≥0∞} (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w)) :
    MemLp (dualCone p w f) (ENNReal.ofReal q) (weightMeasure z) ∧
      eLpNorm (dualCone p w f) (ENNReal.ofReal q) (weightMeasure z) =
        eLpNorm f (ENNReal.ofReal p) (weightMeasure w) ^ (p - 1) := by
  have hfm := aeMeasurable_of_ae_eq hw.ae_weightMeasure_eq hf.aestronglyMeasurable.aemeasurable
  have hwm := hw.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hzm := hz.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hgm : AEMeasurable (dualCone p w f) volume := hwm.mul (hfm.pow_const _)
  have hgm' := aeMeasurable_of_ae_eq hz.ae_weightMeasure_eq.symm hgm
  have hintegral : (∫⁻ x, dualCone p w f x ^ q ∂weightMeasure z) =
      (∫⁻ x, f x ^ p ∂weightMeasure w) := by
    rw [weightMeasure, weightMeasure, lintegral_withDensity_eq_lintegral_mul₀ hzm (hgm.pow_const _),
      lintegral_withDensity_eq_lintegral_mul₀ hwm (hfm.pow_const _)]
    apply lintegral_congr_ae
    filter_upwards [hw.2.2, hcoeff] with x hx hco
    have hD : ENNReal.ofReal (w x) ^ q =
        ENNReal.ofReal (w x) ^ (q - 1) * ENNReal.ofReal (w x) := by
      calc
        _ = ENNReal.ofReal (w x) ^ (q - 1 + 1) := by rw [sub_add_cancel]
        _ = _ := by rw [ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hx).ne'
          ENNReal.ofReal_ne_top, ENNReal.rpow_one]
    change ENNReal.ofReal (z x) * (ENNReal.ofReal (w x) * f x ^ (p - 1)) ^ q =
      ENNReal.ofReal (w x) * f x ^ p
    rw [ENNReal.mul_rpow_of_nonneg _ _ hc.symm.nonneg, ← ENNReal.rpow_mul,
      hc.sub_one_mul_conj, hD, ← mul_assoc, ← mul_assoc, hco, one_mul]
  have hnorm : eLpNorm (dualCone p w f) (ENNReal.ofReal q) (weightMeasure z) =
      eLpNorm f (ENNReal.ofReal p) (weightMeasure w) ^ (p - 1) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hc.pos).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hc.symm.pos).ne'
      ENNReal.ofReal_ne_top hgm'.aestronglyMeasurable]
    simp only [enorm_eq_self, ENNReal.toReal_ofReal hc.nonneg, ENNReal.toReal_ofReal hc.symm.nonneg,
      hintegral, ← ENNReal.rpow_mul]
    congr 1
    rw [one_div, one_div, inv_mul_eq_div]
    exact (eq_div_iff hc.ne_zero).mpr (by rw [inv_mul_eq_div, hc.div_conj_eq_sub_one])
  refine ⟨?_, hnorm⟩
  change eLpNorm (dualCone p w f) (ENNReal.ofReal q) (weightMeasure z) < ⊤
  rw [hnorm]
  exact ENNReal.rpow_lt_top_of_nonneg hc.sub_one_pos.le hf.eLpNorm_lt_top.ne

private theorem conjugate_sub_one_mul {p q : ℝ} (hc : p.HolderConjugate q) :
    (p - 1) * (q - 1) = 1 := by
  linarith only [hc.mul_eq_add, (show (p - 1) * (q - 1) = p * q - p - q + 1 by ring)]

private theorem dual_density_coefficients {p : ℝ} (hp : 1 < p) {w : Space (Fin d) → ℝ}
    (hw : IsWeight w) :
    ∀ᵐ x ∂volume,
      ENNReal.ofReal (dualWeight p w x) * ENNReal.ofReal (w x) ^ (holderConjugate p - 1) = 1 ∧
      ENNReal.ofReal (w x) * ENNReal.ofReal (dualWeight p w x) ^ (p - 1) = 1 := by
  let q := holderConjugate p
  have hc : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have he : q - 1 = (p - 1)⁻¹ := by
    field_simp [hc.sub_one_ne_zero]
    linear_combination conjugate_sub_one_mul hc
  filter_upwards [hw.2.2] with x hx
  have hD : ENNReal.ofReal (dualWeight p w x) =
      ENNReal.ofReal (w x) ^ (-(p - 1)⁻¹) := by
    unfold dualWeight
    rw [one_div, ENNReal.ofReal_rpow_of_pos hx]
  change _ * _ ^ (q - 1) = 1 ∧ _
  rw [hD, he, ENNReal.rpow_neg]
  constructor
  · exact ENNReal.inv_mul_cancel (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hx)
      (inv_nonneg.mpr hc.sub_one_pos.le)).ne'
      (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hc.sub_one_pos.le) ENNReal.ofReal_ne_top).ne
  · rw [← ENNReal.inv_rpow, ENNReal.rpow_inv_rpow hc.sub_one_ne_zero]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top


private noncomputable def factorMajorant (p : ℝ) (w : Space (Fin d) → ℝ)
    (f : Space (Fin d) → ℝ≥0∞) : Space (Fin d) → ℝ≥0∞ :=
  nonnegativeCubeMaximal f +
    dualCone (holderConjugate p) (dualWeight p w) (nonnegativeCubeMaximal (dualCone p w f))

private theorem factorMajorant_operator {p : ℝ} (hp : 1 < p) {w : Space (Fin d) → ℝ}
    (hw : IsAp p w) {C D : ℝ≥0}
    (hC : IsCubeMaximalBound p w C)
    (hD : IsCubeMaximalBound (holderConjugate p) (dualWeight p w) D) :
    IsMajorantOperator (weightMeasure w) p (C + D ^ (holderConjugate p - 1)) (factorMajorant p w) := by
  let q := holderConjugate p
  let z := dualWeight p w
  let μ := weightMeasure w
  let ν := weightMeasure z
  let J := dualCone p w
  let K := dualCone q z
  let M := @nonnegativeCubeMaximal d
  let T := fun f => K (M (J f))
  let N := fun (f : Space (Fin d) → ℝ≥0∞) => eLpNorm f (ENNReal.ofReal p) μ
  let N' := fun (f : Space (Fin d) → ℝ≥0∞) => eLpNorm f (ENNReal.ofReal q) ν
  have hc : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hz := (hw.duality hp).1
  have haeeq : ae μ = ae ν := hw.2.1.ae_weightMeasure_eq.trans hz.2.1.ae_weightMeasure_eq.symm
  have hcoef := dual_density_coefficients hp hw.2.1
  have hJK (f) (hf : MemLp f (ENNReal.ofReal p) μ) :
      MemLp (J f) (ENNReal.ofReal q) ν ∧ N' (J f) = N f ^ (p - 1) :=
    dualCone_norm hc hw.2.1 hz.2.1 (hcoef.mono fun _ hx => hx.1) hf
  have hKJ (g) (hg : MemLp g (ENNReal.ofReal q) ν) :
      MemLp (K g) (ENNReal.ofReal p) μ ∧ N (K g) = N' g ^ (q - 1) :=
    dualCone_norm hc.symm hz.2.1 hw.2.1 (hcoef.mono fun _ hx => hx.2) hg
  obtain ⟨hM, hMm, hMs, hMi⟩ := cubeMaximalMajorantOperator hp hw hC
  obtain ⟨hM', hM'm, hM's, hM'i⟩ := cubeMaximalMajorantOperator hc.symm.lt hz hD
  have hTm (f g) (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
      (hle : f ≤ᵐ[μ] g) : T f ≤ᵐ[μ] T g := by
    have hJ : J f ≤ᵐ[ν] J g := haeeq ▸ hle.mono fun _ hx => dualCone_mono hp w hx
    have hMJ := hM'm (J f) (J g) (hJK f hf).1 (hJK g hg).1 hJ
    exact haeeq.symm ▸ hMJ.mono fun _ hx => dualCone_mono hc.symm.lt z hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨hJ, hJnorm⟩ := hJK f hf
    obtain ⟨hMJ, hMJnorm⟩ := hM' (J f) hJ
    obtain ⟨hT, hTnorm⟩ := hKJ (M (J f)) hMJ
    obtain ⟨hMf, hMnorm⟩ := hM f hf
    change MemLp (M f + T f) (ENNReal.ofReal p) μ ∧
      N (M f + T f) ≤ ((C + D ^ (q - 1) : ℝ≥0) : ℝ≥0∞) * N f
    refine ⟨hMf.add hT, ?_⟩
    have hq₁ : 1 ≤ ENNReal.ofReal p := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
    have hbound : N (T f) ≤ (D : ℝ≥0∞) ^ (q - 1) * N f := by
      change N (K (M (J f))) ≤ _
      rw [hTnorm]
      calc
        _ ≤ ((D : ℝ≥0∞) * N' (J f)) ^ (q - 1) :=
          ENNReal.rpow_le_rpow hMJnorm hc.symm.sub_one_pos.le
        _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hc.symm.sub_one_pos.le, hJnorm,
            ← ENNReal.rpow_mul, conjugate_sub_one_mul hc, ENNReal.rpow_one]
    calc
      _ ≤ N (M f) + N (T f) := eLpNorm_add_le hq₁
      _ ≤ C * N f + (D : ℝ≥0∞) ^ (q - 1) * N f := add_le_add hMnorm hbound
      _ = _ := by rw [ENNReal.coe_add, ENNReal.coe_rpow_of_nonneg _ hc.symm.sub_one_pos.le,
        add_mul]
  · intro f g hf hg hfg
    exact (hMm f g hf hg hfg).and (hTm f g hf hg hfg) |>.mono fun _ h =>
      add_le_add h.1 h.2
  · intro a f hf
    have hs := hMs a f hf
    have hJf := (hJK f hf).1
    have hMJ : M (fun x => ((a ^ (p - 1) : ℝ≥0) : ℝ≥0∞) * J f x) =ᵐ[ν]
        fun x => ((a ^ (p - 1) : ℝ≥0) : ℝ≥0∞) * M (J f) x :=
      hM's (a ^ (p - 1)) (J f) hJf
    have hMJμ : M (fun x => (a : ℝ≥0∞) ^ (p - 1) * J f x) =ᵐ[μ]
        fun x => (a : ℝ≥0∞) ^ (p - 1) * M (J f) x := by
      rw [← haeeq] at hMJ
      simpa only [ENNReal.coe_rpow_of_nonneg _ hc.sub_one_pos.le] using hMJ
    filter_upwards [hs, hMJμ] with x hx hMx
    change M (fun y => a * f y) x + K (M (J (fun y => a * f y))) x =
      (a : ℝ≥0∞) * (M f x + K (M (J f)) x)
    rw [show M (fun y => (a : ℝ≥0∞) * f y) x = _ from hx,
      show J (fun y => a * f y) = _ from dualCone_scale hp w a f]
    change _ + ENNReal.ofReal (z x) * (M (fun y => (a : ℝ≥0∞) ^ (p - 1) * J f y) x) ^ (q - 1) = _
    rw [hMx, ENNReal.mul_rpow_of_nonneg _ _ hc.symm.sub_one_pos.le, ← ENNReal.rpow_mul,
      conjugate_sub_one_mul hc, ENNReal.rpow_one, mul_add]
    dsimp only [K, dualCone]
    ac_rfl
  · intro f hf hinc hF
    let F := fun x => ⨆ n, f n x
    have hJF : MemLp (fun x => ⨆ n, J (f n) x) (ENNReal.ofReal q) ν := by
      rw [← dualCone_iSup hp w f]
      exact (hJK F hF).1
    have hJinc (n : ℕ) : J (f n) ≤ᵐ[ν] J (f (n + 1)) :=
      haeeq ▸ (hinc n).mono fun _ hx => dualCone_mono hp w hx
    have hMJ := hM'i (fun n => J (f n)) (fun n => (hJK _ (hf n)).1) hJinc hJF
    have hMJF : M (J F) =ᵐ[μ] fun x => ⨆ n, M (J (f n)) x := by
      rw [show J F = _ from dualCone_iSup hp w f]
      exact haeeq.symm ▸ hMJ
    have hTs : T F =ᵐ[μ] fun x => ⨆ n, T (f n) x := by
      filter_upwards [hMJF] with x hx
      change ENNReal.ofReal (z x) * (M (J F) x) ^ (q - 1) = _
      rw [hx]
      exact congrFun (dualCone_iSup hc.symm.lt z (fun n => M (J (f n)))) x
    have hMmono : ∀ᵐ x ∂μ, Monotone fun n => M (f n) x :=
      (eventually_countable_forall.mpr (fun n => hMm _ _ (hf n) (hf (n + 1)) (hinc n))).mono
        fun _ hx => monotone_nat_of_le_succ hx
    have hTmono : ∀ᵐ x ∂μ, Monotone fun n => T (f n) x :=
      (eventually_countable_forall.mpr (fun n => hTm _ _ (hf n) (hf (n + 1)) (hinc n))).mono
        fun _ hx => monotone_nat_of_le_succ hx
    filter_upwards [hMi f hf hinc hF, hTs, hMmono, hTmono] with x hx hy hm ht
    change M F x + T F x = ⨆ n, M (f n) x + T (f n) x
    rw [show M F x = (⨆ n, M (f n) x) from hx, hy]
    exact ENNReal.iSup_add_iSup_of_monotone hm ht


open private weightMeasure_finiteOnCompacts
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.MaximalWeakType
open private ae_ne_top_of_memLp memLp_toReal_and_norm memLp_complex_ofReal enorm_complex_ofReal
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.MaximalMajorants

private theorem exists_positive_memLp {p : ℝ} (hp : 0 < p) {w : Space (Fin d) → ℝ}
    (hw : IsWeight w) :
    ∃ f : Space (Fin d) → ℝ≥0∞,
      (∀ x, 0 < f x) ∧ MemLp f (ENNReal.ofReal p) (weightMeasure w) := by
  let μ := weightMeasure w
  let : IsFiniteMeasureOnCompacts μ := weightMeasure_finiteOnCompacts hw
  obtain ⟨g, hg, hgm, hgi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ (ε := ⊤) (by simp)
  let f := fun x => (g x : ℝ≥0∞) ^ p⁻¹
  have hfm : Measurable f := hgm.coe_nnreal_ennreal.pow_const _
  refine ⟨f, fun x => ENNReal.rpow_pos_of_nonneg (ENNReal.coe_pos.mpr (hg x))
    (inv_nonneg.mpr hp.le), ?_⟩
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hfm.aestronglyMeasurable]
  simpa only [enorm_eq_self, ENNReal.toReal_ofReal hp.le, f,
    ENNReal.rpow_inv_rpow hp.ne'] using hgi

private theorem a1_of_cone_maximal_le {p : ℝ} {w : Space (Fin d) → ℝ}
    (hw : IsAp p w) {f : Space (Fin d) → ℝ≥0∞} {L : ℝ≥0}
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w))
    (hfpos : ∀ᵐ x ∂volume, 0 < f x)
    (hMf : ∀ᵐ x ∂volume, nonnegativeCubeMaximal f x ≤ (L : ℝ≥0∞) * f x) :
    IsAp 1 (fun x => (f x).toReal) ∧ a1Characteristic (fun x => (f x).toReal) ≤ (L : ℝ≥0∞) := by
  have hp : 0 < p := zero_lt_one.trans_le hw.1
  obtain ⟨hR, _⟩ := memLp_toReal_and_norm hp hf
  obtain ⟨hC, _⟩ := memLp_complex_ofReal hR
  have hfin : ∀ᵐ x ∂volume, f x ≠ ⊤ :=
    hw.2.1.ae_weightMeasure_eq ▸ ae_ne_top_of_memLp hp hf
  let g := fun x => (f x).toReal
  have hg : IsWeight g := by
    refine ⟨hw.2.1.1, ?_, ?_⟩
    · intro x
      obtain ⟨s, hs, hi⟩ := hw.locallyIntegrable hC x
      exact ⟨s, hs, by simpa [g] using hi.re⟩
    · filter_upwards [hfpos, hfin] with x hx hn
      exact ENNReal.toReal_pos hx.ne' hn
  have hM_eq : nonnegativeCubeMaximal f = cubeMaximal (fun x => (g x : ℂ)) := by
    apply nonnegativeCubeMaximal_eq_cubeMaximal
    filter_upwards [hfin] with x hx
    rw [enorm_complex_ofReal, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
  have hchar : a1Characteristic g ≤ (L : ℝ≥0∞) := by
    apply (a1Characteristic_iff_maximal (L := L) hg).mpr
    change ∀ᵐ x ∂volume, cubeMaximal (fun x => (g x : ℂ)) x ≤ (L : ℝ≥0∞) * ENNReal.ofReal (g x)
    filter_upwards [hMf, hfin] with x hx hn
    rwa [← hM_eq, ENNReal.ofReal_toReal hn]
  exact ⟨⟨le_rfl, hg, by rw [apCharacteristic, ite_eq_left rfl]; exact hchar.trans_lt ENNReal.coe_lt_top⟩,
    hchar⟩

private theorem factorization_of_maximal_bounds {p : ℝ} (hp : 1 < p)
    {w : Space (Fin d) → ℝ} (hw : IsAp p w) {C D : ℝ≥0} (hC₀ : 1 ≤ C)
    (hC : IsCubeMaximalBound p w C)
    (hD : IsCubeMaximalBound (holderConjugate p) (dualWeight p w) D) :
    let L : ℝ≥0 := 2 * (C + D ^ (holderConjugate p - 1))
    ∃ u v : Space (Fin d) → ℝ, IsAp 1 u ∧ IsAp 1 v ∧
      a1Characteristic u ≤ ((L ^ (p - 1) : ℝ≥0) : ℝ≥0∞) ∧
      a1Characteristic v ≤ (L : ℝ≥0∞) ∧
      w =ᵐ[volume] fun x => u x * v x ^ (1 - p) := by
  let q := holderConjugate p
  let z := dualWeight p w
  let μ := weightMeasure w
  let M := @nonnegativeCubeMaximal d
  let E := C + D ^ (q - 1)
  let L : ℝ≥0 := 2 * E
  have hE : 0 < E := (zero_lt_one.trans_le hC₀).trans_le le_self_add
  have hc : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hz := (hw.duality hp).1
  obtain ⟨h, hpos, hh⟩ := exists_positive_memLp hc.pos hw.2.1
  let H : Space (Fin d) → ℝ≥0∞ := fun x => ⨆ n, majorantIterate E (factorMajorant p w) h n x
  obtain ⟨hH, hdom, _, hSH⟩ :=
    monotoneMajorant hp hE (factorMajorant_operator hp hw hC hD) hh
  change MemLp H (ENNReal.ofReal p) μ at hH
  let J := dualCone p w
  let K := dualCone q z
  have hcoef := dual_density_coefficients hp hw.2.1
  have hJ := (dualCone_norm hc hw.2.1 hz.2.1 (hcoef.mono fun _ hx => hx.1) hH).1
  have hHpos (x) : 0 < H x := (hpos x).trans_le (hdom x)
  have hJpos : ∀ᵐ x ∂volume, 0 < J H x := by
    filter_upwards [hw.2.1.2.2] with x hx
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hx).ne'
      (ENNReal.rpow_pos_of_nonneg (hHpos x) hc.sub_one_pos.le).ne'
  have hSHvol : ∀ᵐ x ∂volume, M H x + K (M (J H)) x ≤ (L : ℝ≥0∞) * H x := by
    have h' : ∀ᵐ x ∂volume, M H x + K (M (J H)) x ≤ (2 * (E : ℝ≥0∞)) * H x :=
      hw.2.1.ae_weightMeasure_eq ▸ hSH
    simpa only [L, ENNReal.coe_mul, ENNReal.coe_two] using h'
  have hMH : ∀ᵐ x ∂volume, M H x ≤ (L : ℝ≥0∞) * H x :=
    hSHvol.mono fun _ hx => le_self_add.trans hx
  have hMJH : ∀ᵐ x ∂volume, M (J H) x ≤ ((L ^ (p - 1) : ℝ≥0) : ℝ≥0∞) * J H x := by
    filter_upwards [hSHvol, hcoef] with x hx hxcoef
    have hle : K (M (J H)) x ≤ (L : ℝ≥0∞) * H x := le_add_self.trans hx
    have hpow : J (K (M (J H))) x ≤ J (fun y => (L : ℝ≥0∞) * H y) x :=
      dualCone_mono hp w (f := K (M (J H))) (g := fun y => (L : ℝ≥0∞) * H y) hle
    have hcancel : J (K (M (J H))) x = M (J H) x := by
      change ENNReal.ofReal (w x) *
          (ENNReal.ofReal (z x) * M (J H) x ^ (q - 1)) ^ (p - 1) = _
      rw [ENNReal.mul_rpow_of_nonneg _ _ hc.sub_one_pos.le, ← ENNReal.rpow_mul,
        mul_comm (q - 1) (p - 1), conjugate_sub_one_mul hc, ENNReal.rpow_one, ← mul_assoc]
      rw [show ENNReal.ofReal (w x) * ENNReal.ofReal (z x) ^ (p - 1) = 1 from hxcoef.2, one_mul]
    rw [hcancel, show J (fun y => (L : ℝ≥0∞) * H y) = _ from dualCone_scale hp w L H] at hpow
    simpa only [ENNReal.coe_rpow_of_nonneg _ hc.sub_one_pos.le] using hpow
  obtain ⟨hv, hvbound⟩ := a1_of_cone_maximal_le hw hH (ae_of_all _ hHpos) hMH
  obtain ⟨hu, hubound⟩ := a1_of_cone_maximal_le hz hJ hJpos hMJH
  let v := fun x => (H x).toReal
  let u := fun x => (J H x).toReal
  refine ⟨u, v, hu, hv, hubound, hvbound, ?_⟩
  have hfinite : ∀ᵐ x ∂volume, H x ≠ ⊤ :=
    hw.2.1.ae_weightMeasure_eq ▸ ae_ne_top_of_memLp hc.pos hH
  filter_upwards [hw.2.1.2.2, hfinite] with x hx hn
  have hV : 0 < v x := ENNReal.toReal_pos (hHpos x).ne' hn
  have hU : u x = w x * v x ^ (p - 1) := by
    change (ENNReal.ofReal (w x) * H x ^ (p - 1)).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.le, ENNReal.toReal_rpow]
  change w x = u x * v x ^ (1 - p)
  rw [hU, mul_assoc, ← Real.rpow_add hV, sub_add_sub_cancel, sub_self, Real.rpow_zero, mul_one]

theorem jonesFactorizationUniform : JonesFactorizationUniform := by
  intro d hd p hp B hB
  let q := holderConjugate p
  let e := 1 / (p - 1)
  have hc : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have he : 0 ≤ e := one_div_nonneg.mpr hc.sub_one_pos.le
  have hBe : 1 ≤ B ^ e := NNReal.one_le_rpow hB he
  obtain ⟨C, hC₀, hC⟩ := cubeMaximal_quantitative_bound (d := d) hd hp B hB
  obtain ⟨D, _, hD⟩ := cubeMaximal_quantitative_bound (d := d) hd hc.symm.lt (B ^ e) hBe
  let L : ℝ≥0 := 2 * (C + D ^ (q - 1))
  let K := max L (L ^ (p - 1))
  have hL : 1 ≤ L := by
    calc
      1 ≤ C := hC₀
      _ ≤ C + D ^ (q - 1) := le_self_add
      _ ≤ L := by dsimp [L]; rw [two_mul]; exact le_self_add
  refine ⟨K, hL.trans (le_max_left _ _), ?_⟩
  intro w hw hwB
  change IsAp p w at hw
  have hσ := hw.duality hp
  have hdB : apCharacteristic q (dualWeight p w) ≤ ((B ^ e : ℝ≥0) : ℝ≥0∞) := by
    rw [hσ.2, ENNReal.coe_rpow_of_nonneg _ he]
    exact ENNReal.rpow_le_rpow hwB he
  obtain ⟨u, v, hu, hv, huL, hvL, heq⟩ :=
    factorization_of_maximal_bounds hp hw hC₀ (hC w hw hwB) (hD _ hσ.1 hdB)
  exact ⟨u, v, hu, hv, huL.trans (ENNReal.coe_le_coe.mpr (le_max_right L _)),
    hvL.trans (ENNReal.coe_le_coe.mpr (le_max_left L _)), heq⟩

theorem jonesFactorization_iff : JonesFactorizationIff := by
  intro d p w hp hw
  change IsWeight w at hw
  constructor
  · intro hpw
    change IsAp p w at hpw
    let B := max 1 (apCharacteristic p w).toNNReal
    have hwB : apCharacteristic p w ≤ (B : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hpw.2.2.ne]
      exact ENNReal.coe_le_coe.mpr (le_max_right 1 _)
    obtain ⟨_, _, h⟩ := jonesFactorizationUniform hw.1 hp B (le_max_left _ _)
    obtain ⟨u, v, hu, hv, _, _, heq⟩ := h w hpw hwB
    exact ⟨u, v, hu, hv, heq⟩
  · rintro ⟨u, v, hu, hv, heq⟩
    let f := fun x => u x * v x ^ (1 - p)
    have hf : IsAp p f := (a1FactorProduct hp hu hv).1
    have heq' : dualWeight p w =ᵐ[volume] dualWeight p f :=
      heq.mono fun x hx => congrArg (fun a : ℝ => a ^ (-(1 / (p - 1)))) hx
    change IsAp p w
    refine ⟨hp.le, hw, ?_⟩
    have hchar : apCharacteristic p w = apCharacteristic p f := by
      simp only [apCharacteristic, hp.ne', ite_false]
      congr 1
      funext Q
      rw [weightAverage_congr heq Q, weightAverage_congr heq' Q]
    rw [hchar]
    exact hf.2.2

end FourierAN06.Weighted
