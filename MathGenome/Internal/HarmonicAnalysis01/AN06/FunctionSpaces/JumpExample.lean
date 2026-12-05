import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesovDifferences
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.JumpExample
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Set Filter
open scoped ENNReal symmDiff Topology

namespace AN06.FunctionSpaces

open AN06.Fourier

noncomputable section

abbrev lineCoordinate : Euclidean 1 ≃ₗᵢ[ℝ] ℝ :=
  Specs.AN06.FunctionSpaces.lineCoordinate

abbrev jumpLp (p : ℝ≥0∞) : EuclideanLp 1 p :=
  Specs.AN06.FunctionSpaces.jumpLp p

abbrev jumpDistribution : Tempered.Distribution 1 :=
  Specs.AN06.FunctionSpaces.jumpDistribution

theorem lineCoordinate_measurePreserving : MeasurePreserving lineCoordinate volume volume :=
  Specs.AN06.FunctionSpaces.lineCoordinate_measurePreserving

private abbrev lineIndicator : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator (fun _ => 1)

private theorem regularLp_jumpLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : Schwartz 1) :
    Tempered.regularLp (jumpLp p) φ = ∫ x, φ x * lineIndicator (lineCoordinate x) ∂volume := by
  rw [Tempered.regularLp_apply]
  apply integral_congr_ae
  filter_upwards [Specs.AN06.FunctionSpaces.jumpLp_coeFn p] with x hx
  rw [hx]

theorem jumpDistribution_apply : Specs.AN06.FunctionSpaces.jumpDistributionApplyType := by
  intro φ
  change jumpDistribution φ = ∫ t, φ (lineCoordinate.symm t) * lineIndicator t ∂volume
  calc
    jumpDistribution φ = ∫ x, φ x * lineIndicator (lineCoordinate x) ∂volume :=
      regularLp_jumpLp_apply 1 φ
    _ = _ := by
      simpa only [lineCoordinate.symm_apply_apply] using
        lineCoordinate_measurePreserving.integral_comp
          lineCoordinate.toHomeomorph.toMeasurableEquiv.measurableEmbedding
          (fun t => φ (lineCoordinate.symm t) * lineIndicator t)

theorem regularLp_jump : Specs.AN06.FunctionSpaces.regularLpJumpType := by
  intro p hp
  apply DFunLike.ext
  intro φ
  exact (regularLp_jumpLp_apply p φ).trans (regularLp_jumpLp_apply 1 φ).symm

/-- Two overlapping unit intervals have symmetric difference of length twice
the separation of their left endpoints. -/
private theorem volume_unitIntervals_symmDiff {a b : ℝ} (hab : a ≤ b) (hb : b ≤ a + 1) :
    volume (Ioo a (a + 1) ∆ Ioo b (b + 1)) = ENNReal.ofReal (2 * (b - a)) := by
  have hinter : Ioo a (a + 1) ∩ Ioo b (b + 1) = Ioo b (a + 1) := by
    ext x
    simp only [mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨⟨_, hxa⟩, hbx, _⟩
      exact ⟨hbx, hxa⟩
    · intro ⟨hbx, hxa⟩
      exact ⟨⟨hab.trans_lt hbx, hxa⟩, hbx, hxa.trans_le (by linarith)⟩
  have hdiff {S T : Set ℝ} (hT : MeasurableSet T)
      (hS : volume S = 1) (hST : S ∩ T = Ioo b (a + 1)) :
      volume (S \ T) = ENNReal.ofReal (b - a) := by
    have hm := measure_sdiff_add_inter (μ := volume) S hT
    rw [hST, Real.volume_Ioo, hS] at hm
    apply (ENNReal.add_left_inj (show ENNReal.ofReal (a + 1 - b) ≠ ∞ from
      ENNReal.ofReal_ne_top)).mp
    rw [hm, ← ENNReal.ofReal_add (sub_nonneg.mpr hab) (sub_nonneg.mpr hb),
      show b - a + (a + 1 - b) = 1 by ring, ENNReal.ofReal_one]
  rw [measure_symmDiff_eq measurableSet_Ioo.nullMeasurableSet measurableSet_Ioo.nullMeasurableSet,
    hdiff measurableSet_Ioo (by rw [Real.volume_Ioo]; ring_nf; exact ENNReal.ofReal_one) hinter,
    hdiff measurableSet_Ioo (by rw [Real.volume_Ioo]; ring_nf; exact ENNReal.ofReal_one)
      (by rw [inter_comm, hinter]),
    ← ENNReal.ofReal_add (sub_nonneg.mpr hab) (sub_nonneg.mpr hab), two_mul]

private theorem volume_shiftedInterval_symmDiff (h : ℝ) (hh : |h| ≤ 1) :
    volume (Ioo (-h) (1 - h) ∆ Ioo (0 : ℝ) 1) = ENNReal.ofReal (2 * |h|) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hh
  by_cases h0 : 0 ≤ h
  · rw [abs_of_nonneg h0, show 1 - h = -h + 1 by ring]
    simpa using volume_unitIntervals_symmDiff (a := -h) (b := 0) (by linarith) (by linarith)
  · rw [abs_of_nonpos (le_of_not_ge h0), symmDiff_comm, show 1 - h = -h + 1 by ring]
    simpa using volume_unitIntervals_symmDiff (a := 0) (b := -h) (by linarith) (by linarith)

private theorem indicator_shift (h x : ℝ) :
    lineIndicator (x + h) = (Ioo (-h) (1 - h)).indicator (fun _ => (1 : ℂ)) x := by
  have hmem : x + h ∈ Ioo (0 : ℝ) 1 ↔ x ∈ Ioo (-h) (1 - h) := by
    simp only [mem_Ioo]
    constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]
  change (Ioo (0 : ℝ) 1).indicator _ (x + h) = _
  by_cases hx : x ∈ Ioo (-h) (1 - h)
  · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun hh => hx (hmem.mp hh))]

private theorem eLpNorm_lineIndicator_difference (p : ℝ≥0∞) (hp : p ≠ 0) (hp' : p ≠ ∞)
    (h : ℝ) (hh : |h| ≤ 1) :
    eLpNorm (fun x => lineIndicator (x + h) - lineIndicator x) p volume =
      ENNReal.ofReal ((2 * |h|) ^ (1 / p.toReal)) := by
  let A := Ioo (-h) (1 - h)
  let B := Ioo (0 : ℝ) 1
  have hA : MeasurableSet A := measurableSet_Ioo
  have hB : MeasurableSet B := measurableSet_Ioo
  let g : ℝ → ℂ := (A ∆ B).indicator (fun _ => 1)
  calc
    _ = eLpNorm (fun x => A.indicator (fun _ => (1 : ℂ)) x -
        B.indicator (fun _ => (1 : ℂ)) x) p volume := by
      apply eLpNorm_congr_ae
      exact Eventually.of_forall fun x => congrArg (fun z => z - lineIndicator x) (indicator_shift h x)
    _ = eLpNorm g p volume := by
      apply eLpNorm_congr_enorm_ae
        (((measurable_const.indicator hA).sub (measurable_const.indicator hB)).aestronglyMeasurable)
        ((measurable_const.indicator (hA.symmDiff hB)).aestronglyMeasurable)
      apply Eventually.of_forall
      intro x
      have hmem : x ∈ A ∆ B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := Iff.rfl
      by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
        simp [hmem, ha, hb]
    _ = _ := by
      rw [show g = (A ∆ B).indicator (fun _ => (1 : ℂ)) from rfl,
        eLpNorm_indicator_const (hA.symmDiff hB).nullMeasurableSet hp hp', enorm_one, one_mul,
        show volume (A ∆ B) = ENNReal.ofReal (2 * |h|) from volume_shiftedInterval_symmDiff h hh]
      exact ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg h))
        (one_div_nonneg.mpr ENNReal.toReal_nonneg)

private theorem jumpLp_difference (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p < ∞)
    (h : Euclidean 1) (hh : ‖h‖ ≤ 1) :
    ‖translateLp h (jumpLp p) - jumpLp p‖ₑ = ENNReal.ofReal ((2 * ‖h‖) ^ (1 / p.toReal)) := by
  let f : ℝ → ℂ := fun x => lineIndicator (x + lineCoordinate h) - lineIndicator x
  have hI : Measurable lineIndicator := measurable_const.indicator measurableSet_Ioo
  have hf : Measurable f := (hI.comp (measurable_id.add_const _)).sub hI
  have hnorm : |lineCoordinate h| = ‖h‖ := by
    rw [← Real.norm_eq_abs, lineCoordinate.norm_map]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [Lp.enorm_def]
  calc
    _ = eLpNorm (f ∘ lineCoordinate) p volume := by
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (translateLp h (jumpLp p)) (jumpLp p),
        translateLp_ae h (jumpLp p), Specs.AN06.FunctionSpaces.jumpLp_coeFn p,
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
          (Specs.AN06.FunctionSpaces.jumpLp_coeFn p)] with x hsub htr hx hxh
      change _ = lineIndicator (lineCoordinate x + lineCoordinate h) - lineIndicator (lineCoordinate x)
      rw [hsub, Pi.sub_apply, htr, hx, hxh, map_add]
    _ = eLpNorm f p volume := eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
      lineCoordinate_measurePreserving
    _ = _ := by
      rw [eLpNorm_lineIndicator_difference p hp0 hp.ne _ (hnorm.trans_le hh), hnorm]

/-- A shift of length (t) attains the translation modulus for (0 < t ≤ 1). -/
theorem jump_translationModulus : Specs.AN06.FunctionSpaces.jumpTranslationModulusType := by
  intro p hp hp' t ht ht'
  change (⨆ (h : Euclidean 1) (_ : ‖h‖ ≤ t), ‖translateLp h (jumpLp p) - jumpLp p‖ₑ) =
    ENNReal.ofReal ((2 * t) ^ (1 / p.toReal))
  apply le_antisymm
  · refine iSup_le fun h => iSup_le fun hh => ?_
    rw [jumpLp_difference p hp' h (hh.trans ht')]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  · have hnorm : ‖lineCoordinate.symm t‖ = t := by
      rw [lineCoordinate.symm.norm_map, Real.norm_eq_abs, abs_of_pos ht]
    have hle : ‖lineCoordinate.symm t‖ ≤ t := hnorm.le
    calc
      ENNReal.ofReal ((2 * t) ^ (1 / p.toReal)) =
          ‖translateLp (lineCoordinate.symm t) (jumpLp p) - jumpLp p‖ₑ := by
        rw [jumpLp_difference p hp' _ (hnorm.trans_le ht'), hnorm]
      _ ≤ _ := le_iSup_of_le (lineCoordinate.symm t)
        (le_iSup (fun _ : ‖lineCoordinate.symm t‖ ≤ t =>
          ‖translateLp (lineCoordinate.symm t) (jumpLp p) - jumpLp p‖ₑ) hle)

private theorem weightedJump_eq (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p < ∞)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    weightedTranslationModulus s (jumpLp p) t =
      ENNReal.ofReal ((2 : ℝ) ^ (1 / p.toReal)) *
        ENNReal.ofReal (t ^ (1 / p.toReal - s)) := by
  change ENNReal.ofReal (t ^ (-s)) *
    Specs.AN06.FunctionSpaces.translationModulus (Specs.AN06.FunctionSpaces.jumpLp p) t = _
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  rw [jump_translationModulus p hp t ht.1 ht.2.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le (-s)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg htwo (1 / p.toReal)),
    Real.mul_rpow htwo ht.1.le, mul_left_comm (t ^ (-s)), ← Real.rpow_add ht.1,
    show -s + 1 / p.toReal = 1 / p.toReal - s by ring]

/-- For finite (q), the weighted power is integrable precisely below the jump threshold. -/
theorem jump_differenceIntegral_finite :
    Specs.AN06.FunctionSpaces.jumpDifferenceIntegralFiniteType := by
  intro s p q hp hq hp' hq'
  have hq0 : 0 < q := zero_lt_one.trans_le hq.out
  have hqR : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hq'.ne
  let a : ℝ := (1 / p.toReal - s) * q.toReal - 1
  let C : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (1 / p.toReal)) ^ q.toReal
  let g : ℝ → ℝ := fun t => t ^ a
  have hg : Measurable g := measurable_id.pow_const _
  have hC0 : C ≠ 0 := by
    exact (ENNReal.rpow_pos_of_nonneg
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)) hqR.le).ne'
  have hCfin : C < ∞ := (ENNReal.rpow_lt_top_iff_of_pos hqR).2 ENNReal.ofReal_lt_top
  have heq :
      (∫⁻ t, weightedTranslationModulus s (jumpLp p) t ^ q.toReal ∂differenceScaleMeasure) =
        C * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (g t) := by
    change (∫⁻ t, weightedTranslationModulus s (jumpLp p) t ^ q.toReal
      ∂((volume : Measure ℝ).restrict (Ioo 0 1)).withDensity (fun t => ENNReal.ofReal t⁻¹)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _
      (measurable_inv.ennreal_ofReal) ((weightedTranslationModulus_measurable s (jumpLp p)).pow_const _),
      ← lintegral_const_mul _ hg.ennreal_ofReal]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change ENNReal.ofReal t⁻¹ * weightedTranslationModulus s (jumpLp p) t ^ q.toReal =
      C * ENNReal.ofReal (t ^ a)
    rw [weightedJump_eq s p hp' ht, ENNReal.mul_rpow_of_nonneg _ _ hqR.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht.1 (1 / p.toReal - s))]
    change ENNReal.ofReal t⁻¹ * (C * ENNReal.ofReal ((t ^ (1 / p.toReal - s)) ^ q.toReal)) = _
    rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le),
      ← Real.rpow_neg_one t, ← Real.rpow_mul ht.1.le, ← Real.rpow_add ht.1]
    congr 3
    simp only [a, sub_eq_add_neg, add_comm]
  have hfinite :
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (g t)) < ∞ ↔
        IntegrableOn g (Ioo (0 : ℝ) 1) := by
    have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo 0 1)] g :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht => Real.rpow_nonneg ht.1.le _
    rw [IntegrableOn, Integrable, hasFiniteIntegral_iff_ofReal hnonneg]
    simp [hg.aestronglyMeasurable]
  have hmul (x : ℝ≥0∞) : C * x < ∞ ↔ x < ∞ :=
    ⟨fun h => ENNReal.lt_top_of_mul_ne_top_right h.ne hC0, ENNReal.mul_lt_top hCfin⟩
  rw [heq, hmul, hfinite, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  change -1 < (1 / p.toReal - s) * q.toReal - 1 ↔ s < 1 / p.toReal
  rw [lt_sub_iff_add_lt, neg_add_cancel, mul_pos_iff_of_pos_right hqR, sub_pos]

/-- The weighted supremum also permits equality at the jump threshold. -/
theorem jump_differenceSup_finite : Specs.AN06.FunctionSpaces.jumpDifferenceSupFiniteType := by
  intro s p hp hp'
  let a : ℝ := 1 / p.toReal - s
  let C : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (1 / p.toReal))
  let T := ⨆ t : Ioo (0 : ℝ) 1, weightedTranslationModulus s (jumpLp p) t
  have hC : 1 ≤ C := by
    change 1 ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / p.toReal))
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by norm_num) (by positivity))
  change T < ∞ ↔ s ≤ 1 / p.toReal
  constructor
  · intro hfin
    by_contra! hs
    have ha : a < 0 := sub_neg.mpr hs
    have hlim := tendsto_rpow_neg_nhdsGT_zero ha
    rw [← nhdsWithin_Ioo_eq_nhdsGT (show (0 : ℝ) < 1 by norm_num)] at hlim
    have := left_nhdsWithin_Ioo_neBot (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨t, hlarge, ht⟩ := ((hlim.eventually_gt_atTop T.toReal).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] 0, t ∈ Ioo (0 : ℝ) 1)).exists
    have hbound : ENNReal.ofReal (t ^ a) ≤ T := calc
      ENNReal.ofReal (t ^ a) = 1 * ENNReal.ofReal (t ^ a) := (one_mul _).symm
      _ ≤ C * ENNReal.ofReal (t ^ a) := mul_le_mul_left hC _
      _ = weightedTranslationModulus s (jumpLp p) t := (weightedJump_eq s p hp' ht).symm
      _ ≤ T := le_iSup (fun t : Ioo (0 : ℝ) 1 => weightedTranslationModulus s (jumpLp p) t) ⟨t, ht⟩
    have hreal := ENNReal.toReal_mono hfin.ne hbound
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ht.1.le _)] at hreal
    exact hlarge.not_ge hreal
  · intro hs
    have hbound : T ≤ C := by
      refine iSup_le fun t => ?_
      rw [weightedJump_eq s p hp' t.property]
      have ht : ENNReal.ofReal ((t : ℝ) ^ a) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one t.property.1.le t.property.2.le (sub_nonneg.mpr hs))
      exact (mul_le_mul_right ht C).trans_eq (mul_one C)
    exact hbound.trans_lt ENNReal.ofReal_lt_top

/-- The open unit interval indicator has sharp Besov regularity (1/p). -/
theorem jump_besov_iff : Specs.AN06.FunctionSpaces.jumpBesovIffType := by
  intro χ s hs hs' p q hp hq hp'
  have hiff : Specs.AN06.FunctionSpaces.Besov χ s p q Specs.AN06.FunctionSpaces.jumpDistribution ↔
      continuousDifferenceNorm s q (jumpLp p) < ∞ := by
    refine (besov_iff_continuousDifferenceNorm (by decide : 0 < 1) χ s hs hs' p q jumpDistribution).trans ?_
    constructor
    · rintro ⟨f, hf, hfin⟩
      have heq := Tempered.regularLp_injective (hf.trans (regularLp_jump p).symm)
      rwa [heq] at hfin
    · exact fun hfin => ⟨jumpLp p, regularLp_jump p, hfin⟩
  refine hiff.trans ?_
  change (‖jumpLp p‖ₑ + (if q = ∞ then
      ⨆ t : Ioo (0 : ℝ) 1, weightedTranslationModulus s (jumpLp p) t
    else (∫⁻ t, weightedTranslationModulus s (jumpLp p) t ^ q.toReal ∂differenceScaleMeasure) ^
      q.toReal⁻¹) < ∞) ↔ _
  rw [ENNReal.add_lt_top]
  simp only [Lp.enorm_def, Lp.eLpNorm_lt_top, true_and]
  by_cases hq' : q = ∞
  · rw [ite_eq_left hq', jump_differenceSup_finite s p hp']
    simp [hq', le_iff_lt_or_eq]
  · have hqfin := lt_top_iff_ne_top.mpr hq'
    have hqR : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq.out).ne' hq'
    rw [ite_eq_right hq', ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hqR),
      jump_differenceIntegral_finite s p q hp' hqfin]
    simp [hq']

end

end AN06.FunctionSpaces
