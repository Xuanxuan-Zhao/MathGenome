import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.InverseDistribution
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.ExactK
import Mathlib.MeasureTheory.Integral.Layercake

/-! The exact (K)-functional for the couple (L^1,L^\infty). -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace AN06.Interpolation

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

section

variable {μ : Measure X} {f g h : X → E} {t : ℝ}

/-- The integral of the excess above a level is the distribution tail above that level. -/
private theorem lintegral_excess_eq_tail (hf : AEStronglyMeasurable f μ) (c : ℝ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ - c) ∂μ) =
      ∫⁻ a in Ioi c, distribution μ f a ∂volume := by
  let excess : X → ℝ := fun x => max (‖f x‖ - c) 0
  have hm : AEMeasurable excess μ := (hf.norm.aemeasurable.sub aemeasurable_const).max
    aemeasurable_const
  have hann : 0 ≤ᵐ[μ] excess := ae_of_all _ fun x => le_max_right _ _
  have htranslate : (fun a : ℝ => a + c) ⁻¹' Ioi c = Ioi 0 := by
    ext a
    simp
  calc
    _ = ∫⁻ x, ENNReal.ofReal (excess x) ∂μ := by
      apply lintegral_congr
      intro x
      simp [excess, ENNReal.ofReal_max]
    _ = ∫⁻ a in Ioi (0 : ℝ), μ {x | a < excess x} ∂volume :=
      lintegral_eq_lintegral_meas_lt μ hann hm
    _ = ∫⁻ a in Ioi (0 : ℝ), distribution μ f (a + c) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
      change μ {x | a < excess x} = μ {x | a + c < ‖f x‖}
      congr 1
      ext x
      simp only [excess, mem_ofPred_eq, lt_max_iff, (not_lt_of_ge (mem_Ioi.mp ha).le), or_false]
      exact lt_sub_iff_add_lt
    _ = _ := by
      rw [← htranslate]
      exact (measurePreserving_add_right volume c).setLIntegral_comp_preimage
        measurableSet_Ioi (antitone_distribution μ f).measurable

private theorem split_lintegral_truncated_distribution {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ a in Ioi (0 : ℝ), min (ENNReal.ofReal t) (distribution μ f a) ∂volume) =
      (∫⁻ a in Ioo (0 : ℝ) c, min (ENNReal.ofReal t) (distribution μ f a) ∂volume) +
      ∫⁻ a in Ioi c, min (ENNReal.ofReal t) (distribution μ f a) ∂volume := by
  conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi hc]
  rw [lintegral_union measurableSet_Ioi (disjoint_left.mpr fun a ha hb =>
    (not_lt_of_ge (mem_Ioc.mp ha).2) (mem_Ioi.mp hb)), restrict_Ioo_eq_restrict_Ioc]

private theorem lintegral_truncated_distribution_le {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ a in Ioi (0 : ℝ), min (ENNReal.ofReal t) (distribution μ f a) ∂volume) ≤
      (∫⁻ a in Ioi c, distribution μ f a ∂volume) +
        ENNReal.ofReal t * ENNReal.ofReal c := by
  rw [split_lintegral_truncated_distribution hc, add_comm]
  apply add_le_add
  · exact lintegral_mono fun _ => min_le_right _ _
  · calc
      _ ≤ ∫⁻ _ in Ioo (0 : ℝ) c, ENNReal.ofReal t ∂volume :=
        lintegral_mono fun _ => min_le_left _ _
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero]

private theorem lintegral_rearrangement_le_cost (ht : 0 < t)
    (hgh : LebesgueDecomposition μ 1 ∞ f g h) :
    (∫⁻ s in Ioo (0 : ℝ) t, rearrangement μ f s ∂volume) ≤
      eLpNorm g 1 μ + ENNReal.ofReal t * eLpNorm h ∞ μ := by
  obtain ⟨hg, hh, heq⟩ := hgh
  have hf := (hg.aestronglyMeasurable.add hh.aestronglyMeasurable).congr heq
  let c := (eLpNorm h ∞ μ).toReal
  have hc : ENNReal.ofReal c = eLpNorm h ∞ μ := ENNReal.ofReal_toReal hh.eLpNorm_ne_top
  have hhbound : ∀ᵐ x ∂μ, ‖h x‖ ≤ c := by
    filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := h)] with x hx
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rw [ofReal_norm, hc, eLpNorm_exponent_top hh.aestronglyMeasurable]
    exact hx
  have hexcess :
      (∫⁻ a in Ioi c, distribution μ f a ∂volume) ≤ eLpNorm g 1 μ := by
    rw [← lintegral_excess_eq_tail hf c, eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable]
    apply lintegral_mono_ae
    filter_upwards [heq, hhbound] with x hsum hbound
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have htriangle : ‖f x‖ ≤ ‖g x‖ + ‖h x‖ := by
      rw [← hsum]
      exact norm_add_le _ _
    linarith
  rw [lintegral_rearrangement_eq hf.norm.aemeasurable ht, ← hc]
  exact (lintegral_truncated_distribution_le ENNReal.toReal_nonneg).trans
    (add_le_add_left hexcess _)

private theorem lintegral_rearrangement_eq_excess_add (hf : AEStronglyMeasurable f μ)
    (ht : 0 < t) {c : ℝ} (hc : 0 ≤ c) (hquantile : ENNReal.ofReal c = rearrangement μ f t) :
    (∫⁻ s in Ioo (0 : ℝ) t, rearrangement μ f s ∂volume) =
      (∫⁻ x, ENNReal.ofReal (‖f x‖ - c) ∂μ) + ENNReal.ofReal t * ENNReal.ofReal c := by
  have hbelow :
      (∫⁻ a in Ioo (0 : ℝ) c, min (ENNReal.ofReal t) (distribution μ f a) ∂volume) =
        ENNReal.ofReal t * ENNReal.ofReal c := by
    calc
      _ = ∫⁻ _ in Ioo (0 : ℝ) c, ENNReal.ofReal t ∂volume := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with a ha
        have hlt : ENNReal.ofReal a < rearrangement μ f t :=
          hquantile ▸ (ENNReal.ofReal_lt_ofReal_iff (ha.1.trans ha.2)).mpr ha.2
        exact min_eq_left ((lt_rearrangement_iff hf.norm.aemeasurable ht ha.1.le).mp hlt).le
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
  have habove :
      (∫⁻ a in Ioi c, min (ENNReal.ofReal t) (distribution μ f a) ∂volume) =
        ∫⁻ a in Ioi c, distribution μ f a ∂volume := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
    refine min_eq_right (le_of_not_gt fun hlt => ?_)
    have hle : rearrangement μ f t ≤ ENNReal.ofReal a :=
      hquantile ▸ ENNReal.ofReal_le_ofReal (mem_Ioi.mp ha).le
    exact hle.not_gt ((lt_rearrangement_iff hf.norm.aemeasurable ht
      (hc.trans (mem_Ioi.mp ha).le)).mpr hlt)
  rw [lintegral_rearrangement_eq hf.norm.aemeasurable ht, split_lintegral_truncated_distribution hc,
    hbelow, habove, lintegral_excess_eq_tail hf c, add_comm]

end

variable [NormedSpace ℝ E] {μ : Measure X} {f : X → E} {t : ℝ}

/-- Radial clipping at level `c`. Scalar division is total at a zero input. -/
private noncomputable def clip (c : ℝ) (z : E) : E :=
  min 1 (c / ‖z‖) • z

private theorem norm_clip (c : ℝ) (hc : 0 ≤ c) (z : E) :
    ‖clip c z‖ = min ‖z‖ c := by
  by_cases hz : z = 0
  · simp [clip, hz, min_eq_left hc]
  rw [clip, norm_smul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hc (norm_nonneg z)))]
  rw [min_mul_of_nonneg _ _ (norm_nonneg z), one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

private theorem norm_sub_clip (c : ℝ) (hc : 0 ≤ c) (z : E) :
    ‖z - clip c z‖ = max (‖z‖ - c) 0 := by
  let k : ℝ := min 1 (c / ‖z‖)
  have hk : 0 ≤ k := le_min zero_le_one (div_nonneg hc (norm_nonneg z))
  have hk' : k ≤ 1 := min_le_left _ _
  have hnorm : k * ‖z‖ = min ‖z‖ c := by
    have h := norm_clip c hc z
    rwa [clip, ← show k = min 1 (c / ‖z‖) from rfl, norm_smul, Real.norm_of_nonneg hk] at h
  change ‖z - k • z‖ = _
  have hsub : z - k • z = (1 - k) • z := by rw [sub_smul, one_smul]
  rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hk'),
    sub_mul, one_mul, hnorm]
  by_cases hz : ‖z‖ ≤ c
  · rw [min_eq_left hz, sub_self, max_eq_right (sub_nonpos.mpr hz)]
  · rw [min_eq_right (le_of_not_ge hz), max_eq_left (sub_nonneg.mpr (le_of_not_ge hz))]

/-- The exact $K$-functional for $L^1,L^\infty$ is the initial integral of
the decreasing rearrangement. -/
theorem lebesgueK_one_top_eq_lintegral_rearrangement
    (hf : MemLebesgueSum μ 1 ∞ f) (ht : 0 < t) :
    lebesgueK μ 1 ∞ f t = ∫⁻ s in Ioo (0 : ℝ) t, rearrangement μ f s ∂volume := by
  have hlower : (∫⁻ s in Ioo (0 : ℝ) t, rearrangement μ f s ∂volume) ≤
      lebesgueK μ 1 ∞ f t := by
    apply le_sInf
    rintro _ ⟨g, h, hgh, rfl⟩
    exact lintegral_rearrangement_le_cost ht hgh
  have hfinite := hlower.trans_lt ((lebesgueK_lt_top_iff μ 1 ∞ f t).mpr hf)
  have hquantile_finite : rearrangement μ f t ≠ ∞ := by
    intro heq
    have hle : (∫⁻ _ in Ioo (0 : ℝ) t, rearrangement μ f t ∂volume) ≤
        ∫⁻ s in Ioo (0 : ℝ) t, rearrangement μ f s ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      exact antitone_rearrangement μ f hs.2.le
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, heq,
      ENNReal.top_mul (ENNReal.ofReal_pos.mpr ht).ne'] at hle
    exact (hle.trans_lt hfinite).false
  let c := (rearrangement μ f t).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hquantile : ENNReal.ofReal c = rearrangement μ f t :=
    ENNReal.ofReal_toReal hquantile_finite
  have hfm : AEStronglyMeasurable f μ := by
    obtain ⟨g, h, hg, hh, heq⟩ := hf
    exact (hg.aestronglyMeasurable.add hh.aestronglyMeasurable).congr heq
  let h : X → E := fun x => clip c (f x)
  let g : X → E := fun x => f x - h x
  have hclip : AEStronglyMeasurable h μ := by
    have hcoeff : AEMeasurable (fun x => min 1 (c / ‖f x‖)) μ :=
      aemeasurable_const.min (aemeasurable_const.div hfm.norm.aemeasurable)
    exact hcoeff.aestronglyMeasurable.smul hfm
  have hresidual : AEStronglyMeasurable g μ := hfm.sub hclip
  have hgNorm : eLpNorm g 1 μ = ∫⁻ x, ENNReal.ofReal (‖f x‖ - c) ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm hresidual]
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, show ‖g x‖ = max (‖f x‖ - c) 0 from norm_sub_clip c hc (f x)]
    simp
  have hformula := lintegral_rearrangement_eq_excess_add hfm ht hc hquantile
  rw [← hgNorm] at hformula
  have hgMem : MemLp g 1 μ := by
    rw [memLp_iff]
    rw [hformula] at hfinite
    exact (ENNReal.add_lt_top.mp hfinite).1
  have hclipBound : ∀ᵐ x ∂μ, ‖h x‖ ≤ c :=
    ae_of_all _ fun x => (norm_clip c hc (f x)).trans_le (min_le_right _ _)
  have hhMem := memLp_top_of_bound hclip c hclipBound
  have hgh : LebesgueDecomposition μ 1 ∞ f g h :=
    ⟨hgMem, hhMem, ae_of_all _ fun x => sub_add_cancel (f x) (h x)⟩
  have hhNorm : eLpNorm h ∞ μ ≤ ENNReal.ofReal c := by
    rw [eLpNorm_exponent_top hclip]
    exact eLpNormEssSup_le_of_ae_bound hclipBound
  refine le_antisymm ?_ hlower
  calc
    lebesgueK μ 1 ∞ f t ≤ eLpNorm g 1 μ + ENNReal.ofReal t * eLpNorm h ∞ μ :=
      sInf_le ⟨g, h, hgh, rfl⟩
    _ ≤ eLpNorm g 1 μ + ENNReal.ofReal t * ENNReal.ofReal c :=
      add_le_add le_rfl (mul_le_mul_right hhNorm _)
    _ = _ := hformula.symm

end AN06.Interpolation
