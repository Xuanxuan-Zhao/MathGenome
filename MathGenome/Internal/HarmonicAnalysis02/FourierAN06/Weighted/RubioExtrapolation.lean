import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Weighted.RubioExtrapolation
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.ExtrapolateBelow
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.ExtrapolateAbove
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped ENNReal NNReal

namespace FourierAN06.Weighted

open AN06.Weighted Specs.AN06.Geometry Specs.FourierAN06.Weighted

open private weightedLpNorm_eq_moment moment_eq_norm_rpow
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.ExtrapolateBelow

private theorem ae_eq_weightMeasure {d : ℕ} (w : Point d → ℝ)
    {f g : Point d → ℝ≥0∞} (h : f =ᵐ[volume] g) : f =ᵐ[weightMeasure w] g :=
  h.filter_mono (withDensity_absolutelyContinuous volume _).ae_le

private theorem weightedMoment_congr_ae {d : ℕ} (p : ℝ) (w : Point d → ℝ)
    {f g : Point d → ℝ≥0∞} (h : f =ᵐ[volume] g) :
    weightedMoment p w f = weightedMoment p w g :=
  lintegral_congr_ae ((ae_eq_weightMeasure w h).mono fun _ hx =>
    congrArg (fun a : ℝ≥0∞ => a ^ p) hx)

/-- Rubio de Francia extrapolation at every exponent in the open range. -/
theorem rubioExtrapolation : RubioExtrapolation := by
  intro d hd p₀ p hp₀ hp Φ hΦ B hB
  rcases lt_trichotomy p p₀ with hlt | rfl | hgt
  · exact extrapolateBelow hd hp hlt Φ hΦ B hB
  · have hp_pos : 0 < p := zero_lt_one.trans hp
    have hroot : 0 ≤ 1 / p := one_div_nonneg.mpr hp_pos.le
    let R : ℝ≥0 := Φ B ^ (1 / p)
    let C : ℝ≥0 := max 1 R
    refine ⟨C, le_max_left _ _, ?_⟩
    intro family hbase w hw hwB F G hpair hG
    obtain ⟨hF, _, hestimate⟩ := hbase hpair
    have hFw : AEMeasurable F (weightMeasure w) :=
      hF.mono_ac (withDensity_absolutelyContinuous volume _)
    have hGmom := moment_eq_norm_rpow hp_pos hG.aestronglyMeasurable.aemeasurable
    have hGfinite : weightedMoment p w G < ⊤ := by
      rw [hGmom]
      exact ENNReal.rpow_lt_top_of_nonneg hp_pos.le hG.eLpNorm_lt_top.ne
    change apCharacteristic p w ≤ (B : ℝ≥0∞) at hwB
    have hwB' : (apCharacteristic p w).toNNReal ≤ B := by
      simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hwB
    have hmoment : weightedMoment p w F ≤ (Φ B : ℝ≥0∞) * weightedMoment p w G :=
      (hestimate w hw hGfinite).trans
        (mul_le_mul' (ENNReal.coe_le_coe.mpr (hΦ hwB')) le_rfl)
    have hnorm : weightedLpNorm p w F ≤ (R : ℝ≥0∞) * weightedLpNorm p w G := by
      rw [weightedLpNorm_eq_moment hp_pos hFw,
        weightedLpNorm_eq_moment hp_pos hG.aestronglyMeasurable.aemeasurable,
        ENNReal.coe_rpow_of_nonneg _ hroot, ← ENNReal.mul_rpow_of_nonneg _ _ hroot]
      exact ENNReal.rpow_le_rpow hmoment hroot
    have hnorm' : weightedLpNorm p w F ≤ (C : ℝ≥0∞) * weightedLpNorm p w G :=
      hnorm.trans (mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_right 1 R)) le_rfl)
    exact ⟨memLp_iff.mpr (hnorm'.trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hG.eLpNorm_lt_top)), hnorm'⟩
  · obtain ⟨D, hD⟩ := extrapolateAbove hd hp₀ hgt Φ hΦ B hB
    refine ⟨max 1 D, le_max_left _ _, ?_⟩
    intro family hbase w hw hwB F G hpair hG
    let reps : Set ((Point d → ℝ≥0∞) × (Point d → ℝ≥0∞)) :=
      {fg | ∃ f g, (f, g) ∈ family ∧ f =ᵐ[volume] fg.1 ∧ g =ᵐ[volume] fg.2}
    have hreps : ExtrapolationHypothesis p₀ Φ reps := by
      intro f' g' hfg _ _ W hW hfin
      obtain ⟨f, g, hpair, hf, hg⟩ := hfg
      change weightedMoment p₀ W g' < ⊤ at hfin
      change weightedMoment p₀ W f' ≤
        (Φ (apCharacteristic p₀ W).toNNReal : ℝ≥0∞) * weightedMoment p₀ W g'
      rw [← weightedMoment_congr_ae p₀ W hf, ← weightedMoment_congr_ae p₀ W hg]
      exact (hbase hpair).2.2 W hW (weightedMoment_congr_ae p₀ W hg ▸ hfin)
    obtain ⟨hF, hGmeas, _⟩ := hbase hpair
    have hF' : F =ᵐ[volume] hF.mk F := hF.ae_eq_mk
    have hG' : G =ᵐ[volume] hGmeas.mk G := hGmeas.ae_eq_mk
    have hFw := ae_eq_weightMeasure w hF'
    have hGw := ae_eq_weightMeasure w hG'
    obtain ⟨hFlp, hnorm⟩ := hD reps hreps w hw hwB (hF.mk F) (hGmeas.mk G)
      ⟨F, G, hpair, hF', hG'⟩ hF.measurable_mk hGmeas.measurable_mk (hG.ae_eq hGw)
    refine ⟨(memLp_congr_ae hFw).2 hFlp, ?_⟩
    change weightedLpNorm p w F ≤ ((max 1 D : ℝ≥0) : ℝ≥0∞) * weightedLpNorm p w G
    simp only [weightedLpNorm, eLpNorm_congr_ae hFw, eLpNorm_congr_ae hGw]
    exact hnorm.trans (mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_right 1 D)) le_rfl)

end FourierAN06.Weighted
