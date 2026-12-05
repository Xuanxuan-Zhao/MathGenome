import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.InverseDistribution
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.LorentzPairing
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Batteries.Tactic.OpenPrivate

/-! Hardy–Littlewood rearrangement and the constant-one Lorentz product bound. -/

open MeasureTheory Set
open scoped ENNReal

namespace AN06.Interpolation

open private volume_pos_ofReal_lt from MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.InverseDistribution

local notation "ν" => (volume.restrict (Ioi (0 : ℝ)))

private theorem measure_positive_levels (z : ℝ≥0∞) :
    ν {a | ENNReal.ofReal a < z} = z := by
  rw [Measure.restrict_apply (measurableSet_lt ENNReal.continuous_ofReal.measurable
    measurable_const), inter_comm]
  exact volume_pos_ofReal_lt z

/-- The product layer-cake formula, with the two level variables on the positive half-line. -/
private theorem lintegral_mul_eq_measure_superlevels {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {F G : X → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ x, F x * G x ∂μ) =
      ∫⁻ z, μ ({x | ENNReal.ofReal z.1 < F x} ∩ {x | ENNReal.ofReal z.2 < G x})
        ∂(Measure.prod ν ν) := by
  classical
  let levels (a : ℝ≥0∞) : Set ℝ := {u | ENNReal.ofReal u < a}
  let K : X → ℝ × ℝ → ℝ≥0∞ :=
    fun x z => (levels (F x) ×ˢ levels (G x)).indicator 1 z
  have hK : Measurable (Function.uncurry K) := by
    let S : Set (X × (ℝ × ℝ)) := {z |
      ENNReal.ofReal z.2.1 < F z.1 ∧ ENNReal.ofReal z.2.2 < G z.1}
    change Measurable (S.indicator (fun _ => 1))
    have hS : MeasurableSet S :=
      (measurableSet_lt (ENNReal.continuous_ofReal.measurable.comp
        (measurable_fst.comp measurable_snd)) (hF.comp measurable_fst)).inter
      (measurableSet_lt (ENNReal.continuous_ofReal.measurable.comp
        (measurable_snd.comp measurable_snd)) (hG.comp measurable_fst))
    exact measurable_const.indicator hS
  have hrow (x : X) : (∫⁻ z, K x z ∂(Measure.prod ν ν)) = F x * G x := by
    have hm (a : ℝ≥0∞) : MeasurableSet (levels a) :=
      measurableSet_lt ENNReal.continuous_ofReal.measurable measurable_const
    change (∫⁻ z, (levels (F x) ×ˢ levels (G x)).indicator 1 z ∂(Measure.prod ν ν)) = _
    rw [lintegral_indicator_one ((hm _).prod (hm _)), Measure.prod_prod,
      measure_positive_levels (F x), measure_positive_levels (G x)]
  have hcol (z : ℝ × ℝ) :
      (∫⁻ x, K x z ∂μ) =
        μ ({x | ENNReal.ofReal z.1 < F x} ∩ {x | ENNReal.ofReal z.2 < G x}) := by
    change (∫⁻ x, ({x | ENNReal.ofReal z.1 < F x} ∩
      {x | ENNReal.ofReal z.2 < G x}).indicator 1 x ∂μ) = _
    exact lintegral_indicator_one ((measurableSet_lt measurable_const hF).inter
      (measurableSet_lt measurable_const hG))
  calc
    _ = ∫⁻ x, ∫⁻ z, K x z ∂(Measure.prod ν ν) ∂μ := by simp only [hrow]
    _ = ∫⁻ z, ∫⁻ x, K x z ∂μ ∂(Measure.prod ν ν) := lintegral_lintegral_swap hK.aemeasurable
    _ = _ := by simp only [hcol]

variable {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜] {μ : Measure X}

private theorem measure_rearranged_superlevels_inter {f g : X → 𝕜}
    (hf : AEMeasurable (fun x => ‖f x‖) μ) (hg : AEMeasurable (fun x => ‖g x‖) μ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ν ({t | ENNReal.ofReal u < rearrangement μ f t} ∩
      {t | ENNReal.ofReal v < rearrangement μ g t}) =
        min (distribution μ f u) (distribution μ g v) := by
  rw [Measure.restrict_apply
    ((measurableSet_lt measurable_const (measurable_rearrangement μ f)).inter
      (measurableSet_lt measurable_const (measurable_rearrangement μ g)))]
  have he :
      ({t | ENNReal.ofReal u < rearrangement μ f t} ∩
        {t | ENNReal.ofReal v < rearrangement μ g t}) ∩ Ioi (0 : ℝ) =
      {t | 0 < t ∧ ENNReal.ofReal t < min (distribution μ f u) (distribution μ g v)} := by
    ext t
    change ((_ < rearrangement μ f t ∧ _ < rearrangement μ g t) ∧ 0 < t) ↔
      (0 < t ∧ ENNReal.ofReal t < min (distribution μ f u) (distribution μ g v))
    rw [and_comm, lt_min_iff]
    exact and_congr_right fun ht =>
      and_congr (lt_rearrangement_iff hf ht hu) (lt_rearrangement_iff hg ht hv)
  rw [he, volume_pos_ofReal_lt]

/-- The Hardy–Littlewood inequality for the common decreasing rearrangement. -/
private theorem lintegral_enorm_mul_le_rearrangements [SigmaFinite μ] {f g : X → 𝕜}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ) ≤
      ∫⁻ t, rearrangement μ f t * rearrangement μ g t ∂ν := by
  rw [rearrangement_congr_ae hf.ae_eq_mk, rearrangement_congr_ae hg.ae_eq_mk]
  have he :
      (∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ) =
        ∫⁻ x, ‖hf.mk f x‖ₑ * ‖hg.mk g x‖ₑ ∂μ :=
    lintegral_congr_ae <| (hf.ae_eq_mk.and hg.ae_eq_mk).mono fun x ⟨hx, hy⟩ => by
      dsimp only
      rw [hx, hy]
  rw [he, lintegral_mul_eq_measure_superlevels μ hf.measurable_mk.enorm hg.measurable_mk.enorm,
    lintegral_mul_eq_measure_superlevels ν (measurable_rearrangement μ _) (measurable_rearrangement μ _)]
  apply lintegral_mono_ae
  have hlevels : ∀ᵐ z ∂(Measure.prod ν ν), 0 < z.1 ∧ 0 < z.2 := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  filter_upwards [hlevels] with z hz
  rw [measure_rearranged_superlevels_inter hf.measurable_mk.norm.aemeasurable
    hg.measurable_mk.norm.aemeasurable hz.1.le hz.2.le]
  refine le_min (measure_mono ?_) (measure_mono ?_)
  · intro x hx
    change z.1 < ‖hf.mk f x‖
    have h : ENNReal.ofReal z.1 < ‖hf.mk f x‖ₑ := hx.1
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hz.1.le).mp
      (by simpa only [ofReal_norm] using h)
  · intro x hx
    change z.2 < ‖hg.mk g x‖
    have h : ENNReal.ofReal z.2 < ‖hg.mk g x‖ₑ := hx.2
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hz.2.le).mp
      (by simpa only [ofReal_norm] using h)

private theorem halfLineNorm_eq_eLpNorm {r : ℝ≥0∞} (hr : r ≠ 0) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) : halfLineNorm r F = eLpNorm F r dtOverT := by
  by_cases htop : r = ∞
  · subst r
    rw [eLpNorm_exponent_top hF.aestronglyMeasurable]
    simp [halfLineNorm, RearrangementSpec.halfLineNormValue, eLpNormEssSup]
  · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr htop hF.aestronglyMeasurable]
    simp [halfLineNorm, RearrangementSpec.halfLineNormValue, htop]

private theorem lintegral_rearrangements_le_lorentz {f g : X → 𝕜}
    {p p' : ℝ} {r r' : ℝ≥0∞} (hp : p.HolderConjugate p') [ENNReal.HolderConjugate r r'] :
    (∫⁻ t, rearrangement μ f t * rearrangement μ g t ∂ν) ≤
      lorentzSize μ p r f * lorentzSize μ p' r' g := by
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal t ^ (1 / p) * rearrangement μ f t
  let G : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal t ^ (1 / p') * rearrangement μ g t
  have hF : Measurable F := (ENNReal.continuous_rpow_const.measurable.comp
    ENNReal.continuous_ofReal.measurable).mul (measurable_rearrangement μ f)
  have hG : Measurable G := (ENNReal.continuous_rpow_const.measurable.comp
    ENNReal.continuous_ofReal.measurable).mul (measurable_rearrangement μ g)
  have hFG : AEStronglyMeasurable (fun t => F t * G t) dtOverT :=
    (hF.mul hG).aestronglyMeasurable
  have he :
      (∫⁻ t, F t * G t ∂dtOverT) =
        ∫⁻ t, rearrangement μ f t * rearrangement μ g t ∂ν := by
    change (∫⁻ t, F t * G t ∂(Measure.withDensity ν (fun t => ENNReal.ofReal t⁻¹))) = _
    have hweight : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) :=
      ENNReal.continuous_ofReal.measurable.comp measurable_inv
    rw [lintegral_withDensity_eq_lintegral_mul ν hweight (hF.fun_mul hG)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hs : 1 / p + 1 / p' = 1 := by simpa using hp.one_div_add_one_div
    have hw : ENNReal.ofReal t ^ (1 / p) * ENNReal.ofReal t ^ (1 / p') =
        ENNReal.ofReal t := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hp.one_div_nonneg hp.symm.one_div_nonneg,
        hs, ENNReal.rpow_one]
    change ENNReal.ofReal t⁻¹ * (F t * G t) = _
    dsimp only [F, G]
    rw [mul_mul_mul_comm, hw, ← mul_assoc, ENNReal.ofReal_inv_of_pos ht',
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht').ne' ENNReal.ofReal_ne_top, one_mul]
  rw [← he]
  change _ ≤ halfLineNorm r F * halfLineNorm r' G
  rw [halfLineNorm_eq_eLpNorm (ENNReal.HolderConjugate.ne_zero r r') hF,
    halfLineNorm_eq_eLpNorm (ENNReal.HolderConjugate.ne_zero r' r) hG]
  have hholder := eLpNorm_le_eLpNorm_mul_eLpNorm_of_enorm
    (μ := dtOverT) (p := r) (q := r') (r := 1)
    (fun a b : ℝ≥0∞ => a * b) 1
    (fun ha hb => (ha.aemeasurable.mul hb.aemeasurable).aestronglyMeasurable) hF.aestronglyMeasurable hG.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by simp)
  simpa only [eLpNorm_one_eq_lintegral_enorm hFG, enorm_eq_self, one_mul] using hholder

/-- Lorentz Hölder pairing with constant one, including both secondary endpoints. -/
theorem lorentz_pairing [SigmaFinite μ] {f g : X → 𝕜}
    {p p' : ℝ} {r r' : ℝ≥0∞} (hp : p.HolderConjugate p') (hr : ENNReal.HolderConjugate r r')
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf_fin : lorentzSize μ p r f < ∞) (hg_fin : lorentzSize μ p' r' g < ∞) :
    MemLp (fun x => f x * g x) 1 μ ∧
      eLpNorm (fun x => f x * g x) 1 μ ≤ lorentzSize μ p r f * lorentzSize μ p' r' g := by
  let : ENNReal.HolderConjugate r r' := hr
  have hfg : AEStronglyMeasurable (fun x => f x * g x) μ :=
    (hf.mul hg).aestronglyMeasurable
  have hle :
      eLpNorm (fun x => f x * g x) 1 μ ≤ lorentzSize μ p r f * lorentzSize μ p' r' g := by
    rw [eLpNorm_one_eq_lintegral_enorm hfg]
    simp_rw [enorm_mul]
    exact (lintegral_enorm_mul_le_rearrangements hf hg).trans
      (lintegral_rearrangements_le_lorentz hp)
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top hf_fin hg_fin), hle⟩

end AN06.Interpolation
