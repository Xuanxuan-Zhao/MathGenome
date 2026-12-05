import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.LorentzEmbeddings
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.LebesgueKComparison
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Comparison of the Lebesgue K-functional with the head and tail of the
decreasing rearrangement, including the (L^∞) endpoint. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace AN06.Interpolation

open LebesgueKComparisonSpec

noncomputable abbrev rearrangementHead := @rearrangementHeadValue
noncomputable abbrev rearrangementTail := @rearrangementTailValue
noncomputable abbrev rearrangementK := @rearrangementKValue
noncomputable abbrev clipMagnitude := @clipMagnitudeValue

private theorem kExponent_pos {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p < q) :
    0 < kExponent p q := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hptop : p ≠ ∞ := (hpq.trans_le le_top).ne
  by_cases hq : q = ∞
  · subst q
    simpa [kExponent] using inv_pos.mpr (ENNReal.toReal_pos hp₀ hptop)
  · rw [kExponent, sub_pos, inv_lt_inv₀ (ENNReal.toReal_pos (hpq.pos.ne') hq)
      (ENNReal.toReal_pos hp₀ hptop)]
    exact (ENNReal.toReal_lt_toReal hptop hq).mpr hpq

theorem lebesgueK_scale {p₀ p₁ : ℝ≥0∞} {t : ℝ}
    (hp₀ : 1 ≤ p₀) (hp : p₀ < p₁) (ht : 0 < t) :
    0 < kExponent p₀ p₁ ∧ 0 < t ^ (kExponent p₀ p₁)⁻¹ ∧
    (t ^ (kExponent p₀ p₁)⁻¹) ^ kExponent p₀ p₁ = t := by
  have hb := kExponent_pos hp₀ hp
  refine ⟨hb, Real.rpow_pos_of_pos ht _, ?_⟩
  rw [← Real.rpow_mul ht.le, inv_mul_cancel₀ hb.ne', Real.rpow_one]

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {μ : Measure X} {f g h : X → E}

private theorem rearrangement_le_ofReal_iff (hf : AEStronglyMeasurable f μ)
    {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    rearrangement μ f s ≤ ENNReal.ofReal a ↔ distribution μ f a ≤ ENNReal.ofReal s := by
  simpa only [not_lt] using not_congr (lt_rearrangement_iff hf.norm.aemeasurable hs ha)

private theorem rearrangement_le_of_distribution_le (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (h : ∀ a : ℝ, 0 ≤ a → distribution μ f a ≤ distribution μ g a)
    {s : ℝ} (hs : 0 < s) : rearrangement μ f s ≤ rearrangement μ g s := by
  by_cases hs' : rearrangement μ g s = ∞
  · simp [hs']
  · rw [← ENNReal.ofReal_toReal hs']
    apply (rearrangement_le_ofReal_iff hf hs ENNReal.toReal_nonneg).2
    exact (h _ ENNReal.toReal_nonneg).trans
      ((rearrangement_le_ofReal_iff hg hs ENNReal.toReal_nonneg).1 (by rw [ENNReal.ofReal_toReal hs']))

private theorem eLpNorm_rearrangement_finite (hf : AEStronglyMeasurable f μ)
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hptop : p ≠ ∞) :
    eLpNorm (rearrangement μ f) p (volume.restrict (Ioi 0)) = eLpNorm f p μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hptop
      (measurable_rearrangement μ f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hptop hf]
  simp only [enorm_eq_self, ← ofReal_norm]
  rw [lintegral_rearrangement_rpow_eq hf.norm.aemeasurable (ENNReal.toReal_pos hp₀ hptop)]

private theorem rearrangement_le_eLpNorm_top (hf : AEStronglyMeasurable f μ) {s : ℝ}
    (hs : 0 < s) : rearrangement μ f s ≤ eLpNorm f ∞ μ := by
  by_cases H : eLpNorm f ∞ μ = ∞
  · simp [H]
  · rw [← ENNReal.ofReal_toReal H]
    apply (rearrangement_le_ofReal_iff hf hs ENNReal.toReal_nonneg).2
    have hb : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ∞ μ := by
      rw [eLpNorm_exponent_top hf]
      exact enorm_ae_le_eLpNormEssSup f μ
    have hnull : distribution μ f ((eLpNorm f ∞ μ).toReal) = 0 := by
      change μ {x | (eLpNorm f ∞ μ).toReal < ‖f x‖} = 0
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hb] with x hx
      rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal H, ofReal_norm]
      exact not_lt_of_ge hx
    rw [hnull]
    exact bot_le

private theorem eLpNorm_rearrangement_le (hf : AEStronglyMeasurable f μ)
    {p : ℝ≥0∞} (hp : p ≠ 0) :
    eLpNorm (rearrangement μ f) p (volume.restrict (Ioi 0)) ≤ eLpNorm f p μ := by
  by_cases hptop : p = ∞
  · subst p
    rw [eLpNorm_exponent_top (measurable_rearrangement μ f).aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
    exact rearrangement_le_eLpNorm_top hf hs
  · exact (eLpNorm_rearrangement_finite hf hp hptop).le

private theorem rearrangementHead_eq_eLpNorm {p : ℝ≥0∞} (hp : p ≠ 0) (hptop : p ≠ ∞)
    (v : ℝ) :
    rearrangementHead μ p f v = eLpNorm (rearrangement μ f) p (volume.restrict (Ioo 0 v)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop
    (measurable_rearrangement μ f).aestronglyMeasurable]
  simp only [enorm_eq_self, one_div]
  rfl

private theorem rearrangementTail_eq_eLpNorm {p : ℝ≥0∞} (hp : p ≠ 0) (hptop : p ≠ ∞)
    (v : ℝ) :
    rearrangementTail μ p f v = eLpNorm (rearrangement μ f) p (volume.restrict (Ioi v)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop
    (measurable_rearrangement μ f).aestronglyMeasurable]
  simp [rearrangementTailValue, hptop, one_div]

/-- Decreasingness bounds the profile at a cut by the norm to its left. -/
theorem rearrangement_mul_scale_le_head {p : ℝ≥0∞} (hp : 0 < p) (hptop : p ≠ ∞)
    {v : ℝ} (_hv : 0 < v) :
    ENNReal.ofReal v ^ p.toReal⁻¹ * rearrangement μ f v ≤ rearrangementHead μ p f v := by
  have hr := ENNReal.toReal_pos hp.ne' hptop
  unfold rearrangementHead rearrangementHeadValue
  calc
    _ = (∫⁻ _ in Ioo (0 : ℝ) v, rearrangement μ f v ^ p.toReal ∂volume) ^ p.toReal⁻¹ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr.le), ENNReal.rpow_rpow_inv hr.ne', mul_comm]
    _ ≤ _ := by
      apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hr.le)
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      exact ENNReal.rpow_le_rpow (antitone_rearrangement μ f hs.2.le) hr.le

private theorem scale_mul_rpow_add {v a b : ℝ} (hv : 0 < v) :
    ENNReal.ofReal v ^ a * ENNReal.ofReal v ^ b = ENNReal.ofReal v ^ (a + b) :=
  (ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hv).ne' ENNReal.ofReal_lt_top.ne).symm

private theorem scale_ne_zero {v : ℝ} (hv : 0 < v) (a : ℝ) :
    ENNReal.ofReal v ^ a ≠ 0 :=
  (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hv) ENNReal.ofReal_lt_top.ne).ne'

private theorem positive_measure_split {v : ℝ} (hv : 0 ≤ v) :
    volume.restrict (Ioi 0) = volume.restrict (Ioo 0 v) + volume.restrict (Ioi v) := by
  have hd : Disjoint (Ioc 0 v) (Ioi v) := disjoint_left.mpr fun _ h₁ h₂ => h₂.not_ge h₁.2
  rw [restrict_Ioo_eq_restrict_Ioc, ← Measure.restrict_union hd measurableSet_Ioi,
    Ioc_union_Ioi_eq_Ioi hv]

private theorem eLpNorm_le_split {F : ℝ → ℝ≥0∞} (hF : Measurable F) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (htop : p ≠ ∞) {v : ℝ} (hv : 0 ≤ v) :
    eLpNorm F p (volume.restrict (Ioi 0)) ≤
      eLpNorm F p (volume.restrict (Ioo 0 v)) + eLpNorm F p (volume.restrict (Ioi v)) := by
  have h₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have h₁ : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono htop hp
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal h₀ htop hF.aestronglyMeasurable]
  rw [positive_measure_split hv, lintegral_add_measure, one_div]
  exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity) (inv_le_one_of_one_le₀ h₁)

private theorem eLpNorm_head_const (c : ℝ≥0∞) {p : ℝ≥0∞} (hp₀ : p ≠ 0)
    (hptop : p ≠ ∞) {v : ℝ} :
    eLpNorm (fun _ : ℝ => c) p (volume.restrict (Ioo 0 v)) =
      ENNReal.ofReal v ^ p.toReal⁻¹ * c := by
  rw [eLpNorm_const' _ hp₀ hptop, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  simp [one_div, mul_comm]

private theorem cutoff_decomposition_bound {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p < q)
    {v : ℝ} (hv : 0 < v) (hf : AEStronglyMeasurable f μ)
    (hK : rearrangementK μ p q f v < ∞)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ)
    (hfg : (fun x => g x + h x) =ᵐ[μ] f)
    (hg_bound : ∀ x, ‖g x‖ ≤ ‖f x‖) (hh_norm_bound : ∀ x, ‖h x‖ ≤ ‖f x‖)
    (hg_support : ∀ x, 0 < ‖g x‖ → (rearrangement μ f v).toReal < ‖f x‖)
    (hh_bound : ∀ x, ‖h x‖ ≤ (rearrangement μ f v).toReal) :
    LebesgueDecomposition μ p q f g h ∧
      eLpNorm g p μ + ENNReal.ofReal v ^ kExponent p q * eLpNorm h q μ ≤
        2 * rearrangementK μ p q f v := by
  have hp₀ := (zero_lt_one.trans_le hp : 0 < p).ne'
  have hq₀ := hpq.pos.ne'
  have hptop := (hpq.trans_le le_top).ne
  let H := rearrangementHead μ p f v
  let T := rearrangementTail μ q f v
  let A := ENNReal.ofReal v ^ kExponent p q
  let k := rearrangement μ f v
  have hH : H < ∞ := (ENNReal.add_lt_top.mp hK).1
  have hAT : A * T < ∞ := (ENNReal.add_lt_top.mp hK).2
  have hkhead : ENNReal.ofReal v ^ p.toReal⁻¹ * k ≤ H :=
    rearrangement_mul_scale_le_head hp₀.pos hptop hv
  have hk : k ≠ ∞ := by
    intro hk
    rw [hk, ENNReal.mul_top (scale_ne_zero hv _)] at hkhead
    exact (not_lt_of_ge hkhead hH)
  have hg_le {s : ℝ} (hs : 0 < s) : rearrangement μ g s ≤ rearrangement μ f s :=
    rearrangement_le_of_distribution_le hg hf
      (fun _ _ => measure_mono fun x hx => hx.trans_le (hg_bound x)) hs
  have hh_le {s : ℝ} (hs : 0 < s) : rearrangement μ h s ≤ rearrangement μ f s :=
    rearrangement_le_of_distribution_le hh hf
      (fun _ _ => measure_mono fun x hx => hx.trans_le (hh_norm_bound x)) hs
  have hg_zero {s : ℝ} (hs : v < s) : rearrangement μ g s = 0 := by
    apply le_antisymm ?_ bot_le
    change rearrangement μ g s ≤ (0 : ℝ≥0∞)
    rw [← ENNReal.ofReal_zero]
    apply (rearrangement_le_ofReal_iff hg (hv.trans hs) le_rfl).2
    have hD : distribution μ g 0 ≤ distribution μ f k.toReal :=
      measure_mono fun x hx => hg_support x hx
    apply hD.trans ((rearrangement_le_ofReal_iff hf hv ENNReal.toReal_nonneg).1 ?_)
      |>.trans (ENNReal.ofReal_le_ofReal hs.le)
    rw [ENNReal.ofReal_toReal hk]
  have hh_k {s : ℝ} (hs : 0 < s) : rearrangement μ h s ≤ k := by
    rw [← ENNReal.ofReal_toReal hk]
    apply (rearrangement_le_ofReal_iff hh hs ENNReal.toReal_nonneg).2
    have : distribution μ h k.toReal = 0 := by
      change μ {x | k.toReal < ‖h x‖} = 0
      rw [show {x | k.toReal < ‖h x‖} = ∅ from eq_empty_iff_forall_notMem.mpr
        fun x => (hh_bound x).not_gt, measure_empty]
    rw [this]
    exact bot_le
  have hg_norm : eLpNorm g p μ ≤ H := by
    change _ ≤ rearrangementHead μ p f v
    rw [← eLpNorm_rearrangement_finite hg hp₀ hptop, rearrangementHead_eq_eLpNorm hp₀ hptop]
    refine (eLpNorm_le_split (measurable_rearrangement μ g) hp hptop hv.le).trans ?_
    have hzero : eLpNorm (rearrangement μ g) p (volume.restrict (Ioi v)) = 0 := by
      rw [← eLpNorm_zero (μ := volume.restrict (Ioi v)) (p := p) (ε := ℝ≥0∞)]
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := v))]
        with s hs using hg_zero hs
    rw [hzero, add_zero]
    apply eLpNorm_mono_enorm_ae (measurable_rearrangement μ g).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := v))]
      with s hs using hg_le hs.1
  have hh_norm : eLpNorm h q μ ≤ ENNReal.ofReal v ^ q.toReal⁻¹ * k + T := by
    by_cases hqtop : q = ∞
    · subst q
      refine (show eLpNorm h ∞ μ ≤ k from ?_).trans (le_add_left le_rfl)
      rw [eLpNorm_exponent_top hh]
      apply eLpNormEssSup_le_of_ae_enorm_bound
      exact ae_of_all _ fun x => by
        rw [← ENNReal.ofReal_toReal hk, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hh_bound x)
    · change _ ≤ _ + rearrangementTail μ q f v
      rw [← eLpNorm_rearrangement_finite hh hq₀ hqtop, rearrangementTail_eq_eLpNorm hq₀ hqtop]
      refine (eLpNorm_le_split (measurable_rearrangement μ h) (hp.trans hpq.le) hqtop hv.le).trans ?_
      apply add_le_add
      · rw [← eLpNorm_head_const k hq₀ hqtop]
        apply eLpNorm_mono_enorm_ae (measurable_rearrangement μ h).aestronglyMeasurable
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := v))]
          with s hs using hh_k hs.1
      · apply eLpNorm_mono_enorm_ae (measurable_rearrangement μ h).aestronglyMeasurable
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := v))]
          with s hs using hh_le (hv.trans hs)
  have hh_cost : A * eLpNorm h q μ ≤ H + A * T := by
    refine (mul_le_mul_of_nonneg_left hh_norm bot_le).trans ?_
    rw [mul_add, ← mul_assoc]
    apply add_le_add_left
    change ENNReal.ofReal v ^ kExponent p q * ENNReal.ofReal v ^ q.toReal⁻¹ * k ≤ H
    rw [scale_mul_rpow_add hv, kExponent, sub_add_cancel]
    exact hkhead
  refine ⟨⟨memLp_iff.mpr (hg_norm.trans_lt hH), memLp_iff.mpr ?_, hfg⟩, ?_⟩
  · have hc := hh_cost.trans_lt (ENNReal.add_lt_top.mpr ⟨hH, hAT⟩)
    by_contra! hn
    rw [top_le_iff.mp hn, ENNReal.mul_top (scale_ne_zero hv _)] at hc
    exact (lt_irrefl _ hc)
  · calc
      _ ≤ H + (H + A * T) := add_le_add hg_norm hh_cost
      _ ≤ 2 * rearrangementK μ p q f v := by
        change H + (H + A * T) ≤ 2 * (H + A * T)
        rw [two_mul]
        exact add_le_add_left (le_add_right le_rfl : H ≤ H + A * T) _

private theorem upper_decomposition {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p < q)
    {v : ℝ} (hv : 0 < v) (hf : AEStronglyMeasurable f μ)
    (hK : rearrangementK μ p q f v < ∞) :
    ∃ g h, LebesgueDecomposition μ p q f g h ∧
      eLpNorm g p μ + ENNReal.ofReal v ^ kExponent p q * eLpNorm h q μ ≤
        2 * rearrangementK μ p q f v := by
  let k := (rearrangement μ f v).toReal
  let S : Set X := {x | k < ‖f x‖}
  have hS : NullMeasurableSet S μ := nullMeasurableSet_lt aemeasurable_const hf.norm.aemeasurable
  refine ⟨S.indicator f, Sᶜ.indicator f, cutoff_decomposition_bound hp hpq hv hf hK
    (hf.indicator₀ hS) (hf.indicator₀ hS.compl) ?_
    (norm_indicator_le_norm_self f) (norm_indicator_le_norm_self f) ?_ ?_⟩
  · apply ae_of_all
    intro x
    change S.indicator f x + Sᶜ.indicator f x = f x
    by_cases hx : x ∈ S <;> simp [hx]
  · intro x hx
    by_cases hxS : x ∈ S
    · exact hxS
    · simp [indicator_of_notMem hxS] at hx
  · intro x
    change ‖Sᶜ.indicator f x‖ ≤ k
    by_cases hx : x ∈ S
    · rw [indicator_of_notMem (show x ∉ Sᶜ from by simpa using hx), norm_zero]
      exact ENNReal.toReal_nonneg
    · simpa only [indicator_of_mem (mem_compl hx)] using (not_lt.mp hx)

private theorem norm_clipMagnitude [NormedSpace ℝ E] (x : E) {k : ℝ} (hk : 0 ≤ k) :
    ‖clipMagnitude k x‖ = min ‖x‖ k := by
  unfold clipMagnitude clipMagnitudeValue
  by_cases hx : k < ‖x‖
  · have hx₀ := hk.trans_lt hx
    rw [ite_eq_left hx, norm_smul, Real.norm_of_nonneg (div_nonneg hk hx₀.le),
      div_mul_cancel₀ _ hx₀.ne', min_eq_right hx.le]
  · rw [ite_eq_right hx, min_eq_left (not_lt.mp hx)]

private theorem norm_sub_clipMagnitude [NormedSpace ℝ E] (x : E) {k : ℝ} (hk : 0 ≤ k) :
    ‖x - clipMagnitude k x‖ = max (‖x‖ - k) 0 := by
  unfold clipMagnitude clipMagnitudeValue
  by_cases hx : k < ‖x‖
  · have hx₀ := hk.trans_lt hx
    have hr : k / ‖x‖ ≤ 1 := (div_le_iff₀ hx₀).mpr (by simpa using hx.le)
    have he : x - (k / ‖x‖) • x = (1 - k / ‖x‖) • x := by rw [sub_smul, one_smul]
    rw [ite_eq_left hx, he, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr),
      sub_mul, one_mul, div_mul_cancel₀ _ hx₀.ne', max_eq_left (sub_nonneg.mpr hx.le)]
  · rw [ite_eq_right hx, sub_self, norm_zero,
      max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]

/-- Clipping at the rearranged value preserves phase and gives an admissible split. -/
theorem clipped_lebesgueDecomposition {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} [SigmaFinite μ] {p₀ p₁ : ℝ≥0∞} {f : X → E} {v : ℝ}
    (hp₀ : 1 ≤ p₀) (hp : p₀ < p₁) (hv : 0 < v) (hf : AEStronglyMeasurable f μ)
    (hB : rearrangementK μ p₀ p₁ f v < ∞) :
    let k := (rearrangement μ f v).toReal
    let h := fun x => clipMagnitude k (f x)
    let g := fun x => f x - h x
    LebesgueDecomposition μ p₀ p₁ f g h ∧
      eLpNorm g p₀ μ + ENNReal.ofReal (v ^ kExponent p₀ p₁) * eLpNorm h p₁ μ ≤
        2 * rearrangementK μ p₀ p₁ f v := by
  intro k h g
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  let S : Set X := {x | k < ‖f x‖}
  have hS : NullMeasurableSet S μ := nullMeasurableSet_lt aemeasurable_const hf.norm.aemeasurable
  have hratio : AEStronglyMeasurable (fun x => k / ‖f x‖) μ :=
    aestronglyMeasurable_const.div₀ hf.norm
  have hh : AEStronglyMeasurable h μ := by
    classical
    have hscaled : AEStronglyMeasurable (fun x => (k / ‖f x‖) • f x) μ := hratio.smul hf
    convert AEStronglyMeasurable.piecewise hS hscaled.restrict hf.restrict using 1
    ext x
    by_cases hx : x ∈ S
    · have hx' : k < ‖f x‖ := hx
      simp [h, clipMagnitudeValue, hx, hx']
    · have hx' : ¬k < ‖f x‖ := hx
      simp [h, clipMagnitudeValue, hx, hx']
  have hg : AEStronglyMeasurable g μ := hf.sub hh
  have he : (fun x => g x + h x) =ᵐ[μ] f := ae_of_all _ fun x => sub_add_cancel (f x) (h x)
  rw [← ENNReal.ofReal_rpow_of_nonneg hv.le (kExponent_pos hp₀ hp).le]
  refine cutoff_decomposition_bound hp₀ hp hv hf hB hg hh he ?_ ?_ ?_ ?_
  · intro x
    change ‖f x - clipMagnitude k (f x)‖ ≤ ‖f x‖
    rw [norm_sub_clipMagnitude _ hk]
    exact max_le (sub_le_self _ hk) (norm_nonneg _)
  · intro x
    change ‖clipMagnitude k (f x)‖ ≤ ‖f x‖
    rw [norm_clipMagnitude _ hk]
    exact min_le_left _ _
  · intro x hx
    change 0 < ‖f x - clipMagnitude k (f x)‖ at hx
    rw [norm_sub_clipMagnitude _ hk, lt_max_iff] at hx
    exact sub_pos.mp (hx.resolve_right (lt_irrefl 0))
  · intro x
    change ‖clipMagnitude k (f x)‖ ≤ k
    rw [norm_clipMagnitude _ hk]
    exact min_le_right _ _

/-- The upper estimate holds for a.e. strongly measurable inputs. -/
theorem lebesgueK_le_rearrangementK {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [SigmaFinite μ] {p₀ p₁ : ℝ≥0∞} {f : X → E} {v : ℝ}
    (hp₀ : 1 ≤ p₀) (hp : p₀ < p₁) (hv : 0 < v)
    (hf : AEStronglyMeasurable f μ) :
    lebesgueK μ p₀ p₁ f (v ^ kExponent p₀ p₁) ≤ 2 * rearrangementK μ p₀ p₁ f v := by
  by_cases hB : rearrangementK μ p₀ p₁ f v = ∞
  · simp [hB, ENNReal.mul_top]
  · obtain ⟨g, h, hgh, hcost⟩ := upper_decomposition hp₀ hp hv hf (lt_top_iff_ne_top.mpr hB)
    refine le_trans (sInf_le ⟨g, h, hgh, rfl⟩) ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg hv.le (kExponent_pos hp₀ hp).le]
    exact hcost


private theorem distribution_add_le (g h : X → E) {a b : ℝ} :
    distribution μ (fun x => g x + h x) (a + b) ≤
      distribution μ g a + distribution μ h b := by
  refine (measure_mono (t := {x | a < ‖g x‖} ∪ {x | b < ‖h x‖}) ?_).trans
    (measure_union_le _ _)
  intro x hx
  change a + b < ‖g x + h x‖ at hx
  change a < ‖g x‖ ∨ b < ‖h x‖
  by_contra! hab
  exact hx.not_ge ((norm_add_le _ _).trans (add_le_add hab.1 hab.2))

/-- Superlevel subadditivity yields the rearrangement inequality at two scales. -/
theorem rearrangement_add_le (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ)
    (hfg : (fun x => g x + h x) =ᵐ[μ] f) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    rearrangement μ f (s + u) ≤ rearrangement μ g s + rearrangement μ h u := by
  by_cases hgs : rearrangement μ g s = ∞
  · simp [hgs]
  by_cases hhu : rearrangement μ h u = ∞
  · simp [hhu]
  have hG := (rearrangement_le_ofReal_iff hg hs ENNReal.toReal_nonneg).mp
    (show rearrangement μ g s ≤ ENNReal.ofReal (rearrangement μ g s).toReal by
      rw [ENNReal.ofReal_toReal hgs])
  have hH := (rearrangement_le_ofReal_iff hh hu ENNReal.toReal_nonneg).mp
    (show rearrangement μ h u ≤ ENNReal.ofReal (rearrangement μ h u).toReal by
      rw [ENNReal.ofReal_toReal hhu])
  rw [← rearrangement_congr_ae hfg, ← ENNReal.ofReal_toReal hgs, ← ENNReal.ofReal_toReal hhu,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  apply (rearrangement_le_ofReal_iff (hg.add hh) (add_pos hs hu) (by positivity)).mpr
  exact (distribution_add_le g h).trans (by
    rw [ENNReal.ofReal_add hs.le hu.le]
    exact add_le_add hG hH)

private theorem setLIntegral_dilate_two {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    {S T : Set ℝ} (hT : MeasurableSet T) (hS : (fun s : ℝ => 2 * s) ⁻¹' T = S) :
    (∫⁻ s in T, F s ∂volume) = 2 * ∫⁻ s in S, F (2 * s) ∂volume := by
  have hm : Measurable (fun s : ℝ => 2 * s) := measurable_const.mul measurable_id
  have hmap : Measure.map (fun s : ℝ => 2 * s) ((2 : ℝ≥0∞) • (volume : Measure ℝ)) = volume := by
    rw [Measure.map_smul _ hm.aemeasurable]
    simpa using Real.smul_map_volume_mul_left (a := 2) (by norm_num)
  calc
    _ = ∫⁻ s in T, F s ∂Measure.map (fun s : ℝ => 2 * s) ((2 : ℝ≥0∞) • (volume : Measure ℝ)) := by rw [hmap]
    _ = _ := by
      rw [setLIntegral_map hT hF hm, hS,
        Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

private theorem eLpNorm_dilate_two {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    {S T : Set ℝ} (hT : MeasurableSet T) (hS : (fun s : ℝ => 2 * s) ⁻¹' T = S)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hptop : p ≠ ∞) :
    eLpNorm F p (volume.restrict T) =
      (2 : ℝ≥0∞) ^ p.toReal⁻¹ * eLpNorm (fun s => F (2 * s)) p (volume.restrict S) := by
  have hm : Measurable (fun s => F (2 * s)) := hF.comp (measurable_const.mul measurable_id)
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop hF.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop hm.aestronglyMeasurable, enorm_eq_self, one_div]
  rw [setLIntegral_dilate_two (hF.pow_const _) hT hS, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

private theorem eLpNorm_rearrangement_dilate_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Ioi 0)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ)
    (hfg : (fun x => g x + h x) =ᵐ[μ] f) :
    eLpNorm (fun s => rearrangement μ f (2 * s)) p (volume.restrict S) ≤
      eLpNorm (rearrangement μ g) p (volume.restrict S) +
        eLpNorm (rearrangement μ h) p (volume.restrict S) := by
  refine le_trans (eLpNorm_mono_enorm_ae
    ((measurable_rearrangement μ f).comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    (g := rearrangement μ g + rearrangement μ h) ?_) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) hSm] with s hs
    have hs' : 0 < s := hS hs
    simpa only [enorm_eq_self, Pi.add_apply, two_mul] using rearrangement_add_le hg hh hfg hs' hs'
  · exact eLpNorm_add_le hp

private theorem eLpNorm_rearrangement_restrict_le {p : ℝ≥0∞} (hp : p ≠ 0)
    (hf : AEStronglyMeasurable f μ) {S : Set ℝ} (hS : S ⊆ Ioi 0) :
    eLpNorm (rearrangement μ f) p (volume.restrict S) ≤ eLpNorm f p μ :=
  (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hS)).trans (eLpNorm_rearrangement_le hf hp)

private theorem rearrangement_head_le_cost {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p < q) {v : ℝ}
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ)
    (hfg : (fun x => g x + h x) =ᵐ[μ] f) :
    rearrangementHead μ p f v ≤
      (2 : ℝ≥0∞) ^ p.toReal⁻¹ *
        (eLpNorm g p μ + ENNReal.ofReal (v / 2) ^ kExponent p q * eLpNorm h q μ) := by
  have hp₀ := (zero_lt_one.trans_le hp : 0 < p).ne'
  have hptop := (hpq.trans_le le_top).ne
  have hsub : Ioo (0 : ℝ) (v / 2) ⊆ Ioi 0 := fun _ hs => hs.1
  have hpre : (fun s : ℝ => 2 * s) ⁻¹' Ioo 0 v = Ioo 0 (v / 2) := by
    ext s
    simp only [mem_preimage, mem_Ioo]
    exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [rearrangementHead_eq_eLpNorm hp₀ hptop,
    eLpNorm_dilate_two (measurable_rearrangement μ f) measurableSet_Ioo hpre hp₀ hptop]
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine (eLpNorm_rearrangement_dilate_le hp measurableSet_Ioo hsub hg hh hfg).trans
    (add_le_add (eLpNorm_rearrangement_restrict_le hp₀ hg hsub) ?_)
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Ioo 0 (v / 2)))
    hpq.le (measurable_rearrangement μ h).aestronglyMeasurable
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, one_div, one_div, ← kExponent] at he
  exact he.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (eLpNorm_rearrangement_restrict_le hpq.pos.ne' hh hsub) bot_le)


private theorem rearrangement_head_le_norm {p : ℝ≥0∞} (hp : p ≠ 0) (hptop : p ≠ ∞)
    (hf : AEStronglyMeasurable f μ) (v : ℝ) :
    rearrangementHead μ p f v ≤ eLpNorm f p μ := by
  rw [rearrangementHead_eq_eLpNorm hp hptop]
  exact eLpNorm_rearrangement_restrict_le hp hf fun _ hs => hs.1

private theorem rearrangement_scaled_tail_le_norm {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p < q) (hf : AEStronglyMeasurable f μ)
    {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal u ^ kExponent p q * rearrangementTail μ q f u ≤ eLpNorm f p μ := by
  have hp₀ := (zero_lt_one.trans_le hp : 0 < p).ne'
  have hptop := (hpq.trans_le le_top).ne
  have hpR := ENNReal.toReal_pos hp₀ hptop
  have hweak {s : ℝ} (hs : u ≤ s) :
      ENNReal.ofReal u ^ p.toReal⁻¹ * rearrangement μ f s ≤ eLpNorm f p μ :=
    (mul_le_mul_of_nonneg_left (antitone_rearrangement μ f hs) bot_le).trans
      ((rearrangement_mul_scale_le_head hp₀.pos hptop hu).trans
        (rearrangement_head_le_norm hp₀ hptop hf u))
  by_cases hqtop : q = ∞
  · subst q
    simpa [rearrangementTailValue, kExponent] using hweak (le_refl u)
  have hq₀ := hpq.pos.ne'
  have hqR := ENNReal.toReal_pos hq₀ hqtop
  have hdiff : 0 ≤ q.toReal - p.toReal :=
    sub_nonneg.mpr (ENNReal.toReal_mono hqtop hpq.le)
  have hmoment : (∫⁻ s in Ioi u, rearrangement μ f s ^ p.toReal ∂volume) ≤
      eLpNorm f p μ ^ p.toReal := by
    have he := ENNReal.rpow_le_rpow
      (eLpNorm_rearrangement_restrict_le hp₀ hf (S := Ioi u) fun _ hs => hu.trans hs) hpR.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hptop
      (measurable_rearrangement μ f).aestronglyMeasurable, one_div, ENNReal.rpow_inv_rpow hpR.ne'] at he
    exact he
  have hpow :
      (ENNReal.ofReal u ^ kExponent p q) ^ q.toReal =
        (ENNReal.ofReal u ^ p.toReal⁻¹) ^ (q.toReal - p.toReal) := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, kExponent]
    congr 1
    field_simp [hpR.ne', hqR.ne']
  apply (ENNReal.rpow_le_rpow_iff hqR).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hqR.le, hpow]
  change _ * ((if q = ∞ then _ else _) ^ q.toReal) ≤ _
  rw [ite_eq_right hqtop, ENNReal.rpow_inv_rpow hqR.ne']
  rw [← lintegral_const_mul _ ((measurable_rearrangement μ f).pow_const _)]
  calc
    _ = ∫⁻ s in Ioi u, (ENNReal.ofReal u ^ p.toReal⁻¹ * rearrangement μ f s) ^
        (q.toReal - p.toReal) * rearrangement μ f s ^ p.toReal ∂volume := by
      apply lintegral_congr
      intro s
      have hsplit := ENNReal.rpow_add_of_nonneg (x := rearrangement μ f s)
        (q.toReal - p.toReal) p.toReal hdiff hpR.le
      rw [sub_add_cancel] at hsplit
      rw [hsplit, ENNReal.mul_rpow_of_nonneg _ _ hdiff, mul_assoc]
    _ ≤ ∫⁻ s in Ioi u, (eLpNorm f p μ) ^ (q.toReal - p.toReal) *
        rearrangement μ f s ^ p.toReal ∂volume := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro s hs
      exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hweak hs.le) hdiff) bot_le
    _ ≤ eLpNorm f p μ ^ q.toReal := by
      rw [lintegral_const_mul _ ((measurable_rearrangement μ f).pow_const _)]
      have hsplit := ENNReal.rpow_add_of_nonneg (x := eLpNorm f p μ)
        (q.toReal - p.toReal) p.toReal hdiff hpR.le
      rw [sub_add_cancel] at hsplit
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left hmoment bot_le

private theorem two_rpow_ofReal_scale {b : ℝ} (v : ℝ) (hb : 0 ≤ b) :
    ENNReal.ofReal v ^ b = (2 : ℝ≥0∞) ^ b * ENNReal.ofReal (v / 2) ^ b := by
  conv_lhs => rw [show v = 2 * (v / 2) by ring, ENNReal.ofReal_mul (by norm_num)]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hb]
  norm_num

private theorem two_scale_shift {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p < q)
    (v : ℝ) :
    ENNReal.ofReal v ^ kExponent p q * (2 : ℝ≥0∞) ^ q.toReal⁻¹ =
      (2 : ℝ≥0∞) ^ p.toReal⁻¹ * ENNReal.ofReal (v / 2) ^ kExponent p q := by
  rw [two_rpow_ofReal_scale v (kExponent_pos hp hpq).le,
    mul_right_comm ((2 : ℝ≥0∞) ^ kExponent p q)]
  have H := scale_mul_rpow_add (v := 2) (a := kExponent p q) (b := q.toReal⁻¹) (by norm_num)
  simp only [ENNReal.ofReal_ofNat, kExponent, sub_add_cancel] at H
  exact congrArg (· * ENNReal.ofReal (v / 2) ^ kExponent p q) H

private theorem rearrangement_scaled_tail_le_cost {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p < q) {v : ℝ} (hv : 0 < v)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ)
    (hfg : (fun x => g x + h x) =ᵐ[μ] f) :
    ENNReal.ofReal v ^ kExponent p q * rearrangementTail μ q f v ≤
      (2 : ℝ≥0∞) ^ p.toReal⁻¹ *
        (eLpNorm g p μ + ENNReal.ofReal (v / 2) ^ kExponent p q * eLpNorm h q μ) := by
  have hu : 0 < v / 2 := by positivity
  have hT : rearrangementTail μ q f v ≤ (2 : ℝ≥0∞) ^ q.toReal⁻¹ *
      (rearrangementTail μ q g (v / 2) + eLpNorm h q μ) := by
    by_cases hqtop : q = ∞
    · subst q
      simp only [rearrangementTailValue, ↓reduceIte, ENNReal.toReal_top, inv_zero,
        ENNReal.rpow_zero, one_mul]
      have h := rearrangement_add_le hg hh hfg hu hu
      rw [show v / 2 + v / 2 = v by ring] at h
      exact h.trans (add_le_add_right (rearrangement_le_eLpNorm_top hh hu) _)
    have hq₀ := hpq.pos.ne'
    have hpre : (fun s : ℝ => 2 * s) ⁻¹' Ioi v = Ioi (v / 2) := by
      ext s
      change v < 2 * s ↔ v / 2 < s
      constructor <;> intro hs <;> linarith
    rw [rearrangementTail_eq_eLpNorm hq₀ hqtop, rearrangementTail_eq_eLpNorm hq₀ hqtop,
      eLpNorm_dilate_two (measurable_rearrangement μ f) measurableSet_Ioi hpre hq₀ hqtop]
    apply mul_le_mul_of_nonneg_left _ bot_le
    have hsub : Ioi (v / 2) ⊆ Ioi 0 := fun _ hs => hu.trans hs
    exact (eLpNorm_rearrangement_dilate_le (hp.trans hpq.le) measurableSet_Ioi hsub hg hh hfg).trans
      (add_le_add_right (eLpNorm_rearrangement_restrict_le hq₀ hh hsub) _)
  refine (mul_le_mul_of_nonneg_left hT bot_le).trans ?_
  rw [← mul_assoc, two_scale_shift hp hpq v, mul_assoc, mul_add (ENNReal.ofReal (v / 2) ^ _)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (rearrangement_scaled_tail_le_norm hp hpq hg hu) _) bot_le

private theorem rearrangementK_le_decomposition_cost {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p < q) {v : ℝ} (hv : 0 < v)
    (hfg : LebesgueDecomposition μ p q f g h) :
    rearrangementK μ p q f v ≤
      4 * (eLpNorm g p μ + ENNReal.ofReal (v ^ kExponent p q) * eLpNorm h q μ) := by
  obtain ⟨hg, hh, heq⟩ := hfg
  have h₀ := rearrangement_head_le_cost hp hpq (v := v) hg.aestronglyMeasurable
    hh.aestronglyMeasurable heq
  have h₁ := rearrangement_scaled_tail_le_cost hp hpq hv hg.aestronglyMeasurable
    hh.aestronglyMeasurable heq
  have hpR : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono (hpq.trans_le le_top).ne hp
  have hC : (2 : ℝ≥0∞) ^ p.toReal⁻¹ ≤ 2 := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (x := (2 : ℝ≥0∞)) (by norm_num)
      (inv_le_one_of_one_le₀ hpR)
  have hscale : ENNReal.ofReal (v / 2) ^ kExponent p q ≤ ENNReal.ofReal (v ^ kExponent p q) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hv.le (kExponent_pos hp hpq).le]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) (kExponent_pos hp hpq).le
  have hB := add_le_add h₀ h₁
  refine hB.trans ?_
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul
    (show (2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ p.toReal⁻¹ ≤ 4 from
      (mul_le_mul_of_nonneg_left hC bot_le).trans (by norm_num))
    (add_le_add_right (mul_le_mul_of_nonneg_right hscale bot_le) _) bot_le bot_le

/-- Both exponents can share the same comparison constant, including (p₁=∞). -/
theorem rearrangementK_le_lebesgueK {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp : p₀ < p₁) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
        {μ : Measure X} [SigmaFinite μ] {f : X → E} {v : ℝ},
        0 < v → MemLebesgueSum μ p₀ p₁ f →
        rearrangementK μ p₀ p₁ f v ≤ (C : ℝ≥0∞) *
          lebesgueK μ p₀ p₁ f (v ^ kExponent p₀ p₁) := by
  refine ⟨4, by norm_num, ?_⟩
  intro X E _ _ μ _ f v hv _
  simp only [ENNReal.coe_ofNat]
  rw [mul_comm, ← ENNReal.div_le_iff (by norm_num : (4 : ℝ≥0∞) ≠ 0)
    (by simp : (4 : ℝ≥0∞) ≠ ∞)]
  apply le_sInf
  rintro _ ⟨g, h, hgh, rfl⟩
  rw [ENNReal.div_le_iff (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by simp : (4 : ℝ≥0∞) ≠ ∞),
    mul_comm _ (4 : ℝ≥0∞)]
  exact rearrangementK_le_decomposition_cost hp₀ hp hv hgh

theorem rearrangementK_lt_top_iff {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [SigmaFinite μ] {p₀ p₁ : ℝ≥0∞} {f : X → E} {v : ℝ}
    (hp₀ : 1 ≤ p₀) (hp : p₀ < p₁) (hv : 0 < v)
    (hf : AEStronglyMeasurable f μ) :
    rearrangementK μ p₀ p₁ f v < ∞ ↔ MemLebesgueSum μ p₀ p₁ f := by
  constructor
  · intro hB
    obtain ⟨g, h, hgh, _⟩ := upper_decomposition hp₀ hp hv hf hB
    exact ⟨g, h, hgh⟩
  · intro hsum
    obtain ⟨C, _, hC⟩ := rearrangementK_le_lebesgueK hp₀ hp
    exact (hC hv hsum).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      ((lebesgueK_lt_top_iff μ p₀ p₁ f _).mpr hsum))

end AN06.Interpolation
