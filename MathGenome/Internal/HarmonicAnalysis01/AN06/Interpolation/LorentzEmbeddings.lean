import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.InverseDistribution
import Mathlib.MeasureTheory.Integral.Layercake

/-! Equal exponents and continuous embeddings for Lorentz expressions. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace AN06.Interpolation

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

private theorem measurable_lorentzProfile (μ : Measure X) (f : X → E) (p : ℝ) :
    Measurable (fun t : ℝ => ENNReal.ofReal t ^ (1 / p) * rearrangement μ f t) :=
  ((ENNReal.continuous_rpow_const (y := 1 / p)).comp
    ENNReal.continuous_ofReal).measurable.mul (measurable_rearrangement μ f)

private theorem measurable_dtOverT_density :
    Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) :=
  ENNReal.continuous_ofReal.measurable.comp measurable_inv

private theorem lorentzSize_eq_lintegral_rpow (μ : Measure X) (f : X → E) (p : ℝ)
    {r : ℝ≥0∞} (hr : r ≠ ∞) :
    lorentzSize μ p r f =
      (∫⁻ t, (ENNReal.ofReal t ^ (1 / p) * rearrangement μ f t) ^ r.toReal ∂dtOverT) ^
        (1 / r.toReal) :=
  ite_eq_right hr

private theorem lintegral_eq_iSup_truncation {Z : Type*} [MeasurableSpace Z]
    {ρ : Measure Z} {w : Z → ℝ≥0∞} (hw : AEMeasurable w ρ) :
    (∫⁻ z, w z ∂ρ) = ⨆ n : ℕ, ∫⁻ z, min (w z) n ∂ρ := by
  rw [← lintegral_iSup' (f := fun n z => min (w z) (n : ℝ≥0∞))
    (fun _ => hw.min aemeasurable_const)
    (.of_forall fun z _ _ hab => min_le_min_left (w z) (Nat.cast_le.mpr hab))]
  congr with z
  apply le_antisymm ?_ (iSup_le fun n => min_le_left _ _)
  apply le_of_forall_lt
  intro b hb
  have hbn : b < ⨆ n : ℕ, (n : ℝ≥0∞) := by
    rw [ENNReal.iSup_natCast]
    exact hb.trans_le le_top
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hbn
  exact (lt_min hb hn).trans_le (le_iSup (fun n : ℕ => min (w z) (n : ℝ≥0∞)) n)

private theorem layercake_truncation {Z : Type*} [MeasurableSpace Z]
    {ρ : Measure Z} {w : Z → ℝ≥0∞} (hw : AEMeasurable w ρ) (n : ℕ) :
    (∫⁻ z, min (w z) n ∂ρ) =
      ∫⁻ a in Ioi (0 : ℝ), ρ {z | ENNReal.ofReal a < min (w z) n} ∂volume := by
  have hfin (z : Z) : min (w z) (n : ℝ≥0∞) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
  let g : Z → ℝ := fun z => (min (w z) (n : ℝ≥0∞)).toReal
  have hg : AEMeasurable g ρ :=
    ENNReal.measurable_toReal.comp_aemeasurable (hw.min aemeasurable_const)
  calc
    _ = ∫⁻ z, ENNReal.ofReal (g z) ∂ρ := by
      apply lintegral_congr
      intro z
      exact (ENNReal.ofReal_toReal (hfin z)).symm
    _ = ∫⁻ a in Ioi (0 : ℝ), ρ {z | a < g z} ∂volume :=
      lintegral_eq_lintegral_meas_lt ρ (.of_forall fun _ => ENNReal.toReal_nonneg) hg
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
      congr 1
      ext z
      exact (ENNReal.ofReal_lt_iff_lt_toReal ha.le (hfin z)).symm

/-- Apply real layer cake to finite truncations and take their supremum. -/
private theorem lintegral_eq_of_strict_superlevels {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {u : X → ℝ≥0∞} {v : Y → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v ν)
    (h : ∀ {a : ℝ}, 0 ≤ a →
      μ {x | ENNReal.ofReal a < u x} = ν {y | ENNReal.ofReal a < v y}) :
    (∫⁻ x, u x ∂μ) = ∫⁻ y, v y ∂ν := by
  rw [lintegral_eq_iSup_truncation hu, lintegral_eq_iSup_truncation hv]
  congr with n
  rw [layercake_truncation hu, layercake_truncation hv]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
  by_cases han : ENNReal.ofReal a < (n : ℝ≥0∞)
  · simpa only [lt_min_iff, han, and_true] using h ha.le
  · simp only [lt_min_iff, han, and_false, Set.ofPred_false, measure_empty]

/-- Equimeasurability gives equality of all positive moments, even when they are infinite. -/
theorem lintegral_rearrangement_rpow_eq {μ : Measure X} {f : X → E}
    (hf : AEMeasurable (fun x => ‖f x‖) μ) {p : ℝ} (hp : 0 < p) :
    (∫⁻ t in Ioi (0 : ℝ), rearrangement μ f t ^ p ∂volume) =
      ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ := by
  apply lintegral_eq_of_strict_superlevels
  · exact (ENNReal.continuous_rpow_const.measurable.comp
      (measurable_rearrangement μ f)).aemeasurable
  · exact (ENNReal.continuous_rpow_const.measurable.comp
      ENNReal.continuous_ofReal.measurable).comp_aemeasurable hf
  · intro a ha
    let b := ENNReal.ofReal a ^ p⁻¹
    have hb : b ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp.le)
      ENNReal.ofReal_lt_top.ne
    have hpow : b ^ p = ENNReal.ofReal a := ENNReal.rpow_inv_rpow hp.ne' _
    have hleft : {t : ℝ | ENNReal.ofReal a < rearrangement μ f t ^ p} =
        {t | ENNReal.ofReal b.toReal < rearrangement μ f t} := by
      ext t
      simp only [Set.mem_ofPred_eq, ENNReal.ofReal_toReal hb, ← hpow,
        ENNReal.rpow_lt_rpow_iff hp]
    have hright : {x : X | ENNReal.ofReal a < (ENNReal.ofReal ‖f x‖) ^ p} =
        {x | b.toReal < ‖f x‖} := by
      ext x
      simp only [Set.mem_ofPred_eq, ← hpow, ENNReal.rpow_lt_rpow_iff hp]
      simpa only [ENNReal.ofReal_toReal hb] using
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (p := b.toReal) (q := ‖f x‖)
          ENNReal.toReal_nonneg)
    rw [hleft, hright]
    exact rearrangement_equimeasurable hf ENNReal.toReal_nonneg

/-- The Lorentz and Lebesgue expressions coincide at equal exponents. -/
theorem lorentzSize_self_eq_eLpNorm {μ : Measure X} {f : X → E} {p : ℝ}
    (hf : AEStronglyMeasurable f μ) (hp : 1 ≤ p) :
    lorentzSize μ p (ENNReal.ofReal p) f = eLpNorm f (ENNReal.ofReal p) μ := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  rw [lorentzSize_eq_lintegral_rpow μ f p ENNReal.ofReal_lt_top.ne,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp').ne'
      ENNReal.ofReal_lt_top.ne hf, ENNReal.toReal_ofReal hp'.le]
  congr 1
  unfold dtOverT RearrangementSpec.dtOverTValue
  have hm : Measurable (fun t => (ENNReal.ofReal t ^ (1 / p) * rearrangement μ f t) ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_lorentzProfile μ f p)
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_dtOverT_density hm]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), rearrangement μ f t ^ p ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      simp only [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hp'.le,
        one_div, ENNReal.rpow_inv_rpow hp'.ne']
      rw [ENNReal.ofReal_inv_of_pos ht', ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht').ne' ENNReal.ofReal_lt_top.ne,
        one_mul]
    _ = _ := by simpa only [ofReal_norm] using lintegral_rearrangement_rpow_eq hf.norm.aemeasurable hp'

theorem memLp_iff_lorentzSize_self_lt_top {μ : Measure X} {f : X → E} {p : ℝ}
    (hp : 1 ≤ p) :
    MemLp f (ENNReal.ofReal p) μ ↔
      AEStronglyMeasurable f μ ∧ lorentzSize μ p (ENNReal.ofReal p) f < ∞ := by
  constructor
  · intro h
    exact ⟨h.aestronglyMeasurable,
      (lorentzSize_self_eq_eLpNorm h.aestronglyMeasurable hp).trans_lt h.eLpNorm_lt_top⟩
  · rintro ⟨hf, h⟩
    exact (lorentzSize_self_eq_eLpNorm hf hp).symm.trans_lt h

private theorem inv_two_le_dtOverT_Ioo_half {t : ℝ} (ht : 0 < t) :
    (2 : ℝ≥0∞)⁻¹ ≤ dtOverT (Ioo (t / 2) t) := by
  unfold dtOverT RearrangementSpec.dtOverTValue
  rw [withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict_of_subset]
  · calc
      _ = ENNReal.ofReal (t⁻¹) * volume (Ioo (t / 2) t) := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
          ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1
        field_simp
        ring
      _ = ∫⁻ _ in Ioo (t / 2) t, ENNReal.ofReal t⁻¹ ∂volume := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun s hs =>
        ENNReal.ofReal_le_ofReal (inv_anti₀ (by linarith [hs.1]) hs.2.le)
  · intro s hs
    exact (half_pos ht).trans hs.1

private theorem lorentzProfile_le_two_mul_of_mem_Ioo_half
    (μ : Measure X) (f : X → E) {p s t : ℝ} (hp : 1 ≤ p)
    (hs : s ∈ Ioo (t / 2) t) :
    ENNReal.ofReal t ^ (1 / p) * rearrangement μ f t ≤
      2 * (ENNReal.ofReal s ^ (1 / p) * rearrangement μ f s) := by
  have hq : 0 ≤ 1 / p := one_div_nonneg.mpr (zero_le_one.trans hp)
  have hq' : 1 / p ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le hp)).mpr (by simpa using hp)
  have hscale : ENNReal.ofReal t ^ (1 / p) ≤ 2 * ENNReal.ofReal s ^ (1 / p) := by
    calc
      _ ≤ ENNReal.ofReal (2 * s) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith [hs.1])) hq
      _ = (2 : ℝ≥0∞) ^ (1 / p) * ENNReal.ofReal s ^ (1 / p) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hq]
        norm_num
      _ ≤ _ := mul_le_mul_left
        (by simpa only [ENNReal.rpow_one] using
          ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hq') _
  rw [← mul_assoc]
  exact mul_le_mul' hscale (antitone_rearrangement μ f hs.2.le)

private theorem one_le_toReal_of_one_le {r : ℝ≥0∞} (h : 1 ≤ r) (hr : r ≠ ∞) :
    1 ≤ r.toReal := by
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hr h

/-- A local lower bound on the Lorentz moment controls the profile at every positive scale. -/
theorem lorentzProfile_le_four_mul_lorentzSize (μ : Measure X) (f : X → E)
    {p t : ℝ} {r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) (hrtop : r ≠ ∞) (ht : 0 < t) :
    ENNReal.ofReal t ^ (1 / p) * rearrangement μ f t ≤ 4 * lorentzSize μ p r f := by
  let F : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal s ^ (1 / p) * rearrangement μ f s
  have hr₁ := one_le_toReal_of_one_le hr hrtop
  have hrpos : 0 < r.toReal := zero_lt_one.trans_le hr₁
  have htwo : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hlocal (s : ℝ) (hs : s ∈ Ioo (t / 2) t) : (2 : ℝ≥0∞)⁻¹ * F t ≤ F s := by
    have h := mul_le_mul_right (lorentzProfile_le_two_mul_of_mem_Ioo_half μ f hp hs)
      ((2 : ℝ≥0∞)⁻¹)
    simpa only [F, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero htwo, one_mul] using h
  have hmoment : ((2 : ℝ≥0∞)⁻¹ * F t) ^ r.toReal * (2 : ℝ≥0∞)⁻¹ ≤
      ∫⁻ s, F s ^ r.toReal ∂dtOverT := by
    calc
      _ ≤ ((2 : ℝ≥0∞)⁻¹ * F t) ^ r.toReal * dtOverT (Ioo (t / 2) t) :=
        mul_le_mul_right (inv_two_le_dtOverT_Ioo_half ht) _
      _ = ∫⁻ _ in Ioo (t / 2) t, ((2 : ℝ≥0∞)⁻¹ * F t) ^ r.toReal ∂dtOverT := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ s in Ioo (t / 2) t, F s ^ r.toReal ∂dtOverT :=
        setLIntegral_mono' measurableSet_Ioo fun s hs => ENNReal.rpow_le_rpow (hlocal s hs) hrpos.le
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have hroot : ((2 : ℝ≥0∞)⁻¹ * F t) * (2 : ℝ≥0∞)⁻¹ ≤ lorentzSize μ p r f := by
    rw [lorentzSize_eq_lintegral_rpow μ f p hrtop]
    change _ ≤ (∫⁻ s, F s ^ r.toReal ∂dtOverT) ^ (1 / r.toReal)
    rw [one_div, ENNReal.le_rpow_inv_iff hrpos, ENNReal.mul_rpow_of_nonneg _ _ hrpos.le]
    have hinv : (2 : ℝ≥0∞)⁻¹ ≤ 1 := by norm_num
    exact (mul_le_mul_right (ENNReal.rpow_le_self_of_le_one hinv hr₁) _).trans hmoment
  calc
    F t = 2 * ((2 : ℝ≥0∞)⁻¹ * F t) :=
      (ENNReal.mul_inv_cancel_left two_ne_zero htwo).symm
    _ = 2 * (2 * (((2 : ℝ≥0∞)⁻¹ * F t) * (2 : ℝ≥0∞)⁻¹)) := by
      congr 1
      rw [mul_comm ((2 : ℝ≥0∞)⁻¹ * F t) ((2 : ℝ≥0∞)⁻¹)]
      exact (ENNReal.mul_inv_cancel_left two_ne_zero htwo).symm
    _ ≤ 2 * (2 * lorentzSize μ p r f) := mul_le_mul_right (mul_le_mul_right hroot _) _
    _ = _ := by rw [← mul_assoc]; norm_num

private theorem ae_pos_dtOverT : ∀ᵐ t ∂dtOverT, 0 < t := by
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (μ := volume) measurableSet_Ioi)

private theorem halfLineNorm_le_of_ae_bound {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    {r₀ r₁ B : ℝ≥0∞} (hr₀ : 1 ≤ r₀) (hr₀fin : r₀ ≠ ∞) (hrr : r₀ ≤ r₁)
    (hbound : ∀ᵐ t ∂dtOverT, F t ≤ B) (hnorm : halfLineNorm r₀ F ≤ B) :
    halfLineNorm r₁ F ≤ B := by
  by_cases hr₁fin : r₁ = ∞
  · subst r₁
    unfold halfLineNorm RearrangementSpec.halfLineNormValue
    rw [ite_eq_left rfl]
    exact essSup_le_of_ae_le B hbound isCobounded_le_of_bot
  · have hr₁ : 1 ≤ r₁ := hr₀.trans hrr
    have h₀ : 0 < r₀.toReal := zero_lt_one.trans_le (one_le_toReal_of_one_le hr₀ hr₀fin)
    have h₁ : 0 < r₁.toReal := zero_lt_one.trans_le (one_le_toReal_of_one_le hr₁ hr₁fin)
    have hd : 0 ≤ r₁.toReal - r₀.toReal :=
      sub_nonneg.mpr (ENNReal.toReal_mono hr₁fin hrr)
    rw [halfLineNorm, RearrangementSpec.halfLineNormValue, ite_eq_right hr₀fin,
      one_div, ENNReal.rpow_inv_le_iff h₀] at hnorm
    rw [halfLineNorm, RearrangementSpec.halfLineNormValue, ite_eq_right hr₁fin,
      one_div, ENNReal.rpow_inv_le_iff h₁]
    calc
      _ ≤ ∫⁻ t, B ^ (r₁.toReal - r₀.toReal) * F t ^ r₀.toReal ∂dtOverT := by
        apply lintegral_mono_ae
        filter_upwards [hbound] with t ht
        calc
          _ = F t ^ (r₁.toReal - r₀.toReal) * F t ^ r₀.toReal := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ hd h₀.le, sub_add_cancel]
          _ ≤ _ := mul_le_mul_left (ENNReal.rpow_le_rpow ht hd) _
      _ = B ^ (r₁.toReal - r₀.toReal) * ∫⁻ t, F t ^ r₀.toReal ∂dtOverT :=
        lintegral_const_mul _ (ENNReal.continuous_rpow_const.measurable.comp hF)
      _ ≤ B ^ (r₁.toReal - r₀.toReal) * B ^ r₀.toReal := mul_le_mul_right hnorm _
      _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ hd h₀.le, sub_add_cancel]

/-- Increasing the secondary exponent gives a continuous inclusion, including infinity. -/
theorem lorentzSize_le_of_secondary_le (μ : Measure X) (f : X → E) {p : ℝ} {r₀ r₁ : ℝ≥0∞}
    (hp : 1 ≤ p) (hr₀ : 1 ≤ r₀) (hrr : r₀ ≤ r₁) :
    lorentzSize μ p r₁ f ≤ 4 * lorentzSize μ p r₀ f := by
  have hnorm : lorentzSize μ p r₀ f ≤ 4 * lorentzSize μ p r₀ f := by
    simpa only [one_mul] using
      mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 4 by norm_num) (lorentzSize μ p r₀ f)
  by_cases hinf : r₀ = ∞
  · have hr : r₁ = r₀ := le_antisymm (hinf ▸ le_top) hrr
    rwa [hr]
  · apply halfLineNorm_le_of_ae_bound (measurable_lorentzProfile μ f p) hr₀ hinf hrr _ hnorm
    exact ae_pos_dtOverT.mono (fun _ ht => lorentzProfile_le_four_mul_lorentzSize μ f hp hr₀ hinf ht)

theorem lorentzSize_lt_top_of_secondary_le {μ : Measure X} {f : X → E}
    {p : ℝ} {r₀ r₁ : ℝ≥0∞} (hp : 1 ≤ p) (hr₀ : 1 ≤ r₀) (hrr : r₀ ≤ r₁)
    (hfin : lorentzSize μ p r₀ f < ∞) :
    lorentzSize μ p r₁ f < ∞ :=
  (lorentzSize_le_of_secondary_le μ f hp hr₀ hrr).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfin)

theorem weakSize_le_lorentzSize {μ : Measure X} {f : X → E} {p : ℝ} {r : ℝ≥0∞}
    (hf : AEMeasurable (fun x => ‖f x‖) μ) (hp : 1 ≤ p) (hr : 1 ≤ r) :
    weakSize μ p f ≤ 4 * lorentzSize μ p r f :=
  (lorentzSize_top_eq_weakSize hf hp).symm.trans_le
    (lorentzSize_le_of_secondary_le μ f hp hr le_top)

end AN06.Interpolation
