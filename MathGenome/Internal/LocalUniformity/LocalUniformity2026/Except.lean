import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Except
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Lengths
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalOrthogonality
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace LocalUniformity.Except

open ExceptSpec

noncomputable section

universe u v

variable {N : NilpotentLieGroup.{u,v}} {k : ℕ} {M : FilteredNilmanifold N k}

def normalizedCorrelation_conditional.{a,b} : normalizedCorrelationType.{a,b} :=
  @ExceptSpec.normalizedCorrelation.{a,b}

theorem pointwiseBound_conditional.{a,b} : pointwiseBoundStatement.{a,b} := by
  intro N k M F f C hF hC hf x H hH
  have hn : 0 ≤ AtomSpec.localCorrelation F f x H :=
    Real.iSup_nonneg (fun _ => norm_nonneg _)
  refine ⟨div_nonneg hn hH.le, ?_⟩
  let J : ShortInterval := ⟨x, H⟩
  have hcard : (J.integers.card : ℝ) ≤ H + 1 := by
    have h := (abs_lt.1 (Lengths.interval_card J hH.le)).2
    change (J.integers.card : ℝ) - H < 1 at h
    linarith
  have hf' (n : ℤ) : ‖zeroExtend f n‖ ≤ C := by
    rw [zeroExtend]
    split_ifs with hn
    · exact hf n.toNat (Int.pos_iff_toNat_pos.mp hn)
    · simpa using hC
  have hs (g : M.AdaptedPolynomial) :
      ‖∑ n ∈ J.integers, zeroExtend f n * AtomSpec.nilsequence F g n‖ ≤ (H + 1) * C := by
    calc
      _ ≤ ∑ n ∈ J.integers, ‖zeroExtend f n * AtomSpec.nilsequence F g n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ J.integers, C := Finset.sum_le_sum fun n _ => by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hF _)).trans (hf' n)
      _ = (J.integers.card : ℝ) * C := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hC
  have hb : AtomSpec.localCorrelation F f x H ≤ (H + 1) * C := by
    unfold AtomSpec.localCorrelation
    rcases isEmpty_or_nonempty M.AdaptedPolynomial with he | he
    · rw [iSup_of_empty', Real.sSup_empty]
      positivity
    · exact ciSup_le hs
  unfold normalizedCorrelation
  calc
    _ ≤ (H + 1) * C / H := div_le_div_of_nonneg_right hb hH.le
    _ = _ := by field_simp

private theorem measurable_correlation (F : M.Quotient → ℂ) (f : ArithmeticSequence) (H : ℝ) :
    Measurable (fun x => normalizedCorrelation F f x H) := by
  let endpoints (x : ℝ) : ℤ × ℤ := (⌊x⌋, ⌊x + H⌋)
  have he : Measurable endpoints :=
    (Int.measurable_floor : Measurable (Int.floor : ℝ → ℤ)).prodMk
      ((measurable_id.add (measurable_const (a := H))).floor)
  let value (p : ℤ × ℤ) : ℝ :=
    (⨆ g : M.AdaptedPolynomial,
      ‖∑ n ∈ Finset.Ioc p.1 p.2, zeroExtend f n * AtomSpec.nilsequence F g n‖) / H
  change Measurable (value ∘ endpoints)
  exact (measurable_of_countable value).comp he

private theorem pointwise_proportion (F : M.Quotient → ℂ) (f : ArithmeticSequence)
    {X : ℝ} (hX : 0 < X) (H ε : ℝ) :
    0 ≤ exceptionalProportion F f X H ε ∧ exceptionalProportion F f X H ε ≤ 1 := by
  have hvol : volume.real (Icc X (2 * X)) = X := by
    simp [measureReal_def, Real.volume_Icc, show 2 * X - X = X by ring, hX.le]
  refine ⟨div_nonneg measureReal_nonneg hX.le, (div_le_iff₀ hX).2 ?_⟩
  rw [one_mul]
  exact (measureReal_mono inter_subset_left measure_Icc_lt_top.ne).trans_eq hvol

private theorem mean_nonneg (F : M.Quotient → ℂ) (f : ArithmeticSequence)
    {X H : ℝ} (hX : 0 ≤ X) (hH : 0 ≤ H) : 0 ≤ normalizedMean F f X H :=
  div_nonneg (integral_nonneg (fun _ => Real.iSup_nonneg (fun _ => norm_nonneg _)))
    (mul_nonneg hX hH)

theorem measureBounds_conditional.{a,b} : measureBoundsStatement.{a,b} := by
  intro N k M F f C hF hC hf X H ε hH hHX hε
  have hX : 0 < X := hH.trans_le hHX
  let S := Icc X (2 * X)
  let μ := volume.restrict S
  let B := fun x => normalizedCorrelation F f x H
  let K := C * (1 + 1 / H)
  let E := {x | ε < B x}
  have hB := measurable_correlation F f H
  have hE : MeasurableSet E := measurableSet_lt measurable_const hB
  have hb (x : ℝ) : 0 ≤ B x ∧ B x ≤ K := pointwiseBound_conditional F f C hF hC hf x H hH
  have : IsFiniteMeasure μ := ⟨by simp [μ, S]⟩
  have hI : Integrable B μ :=
    Integrable.of_bound hB.aestronglyMeasurable K (Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (hb x).1).symm ▸ (hb x).2)
  have hμE : μ.real E = volume.real (exceptionalCentres F f X H ε) := by
    rw [show μ = volume.restrict S from rfl, measureReal_restrict_apply hE]
    exact congrArg volume.real (inter_comm E S)
  have hμuniv : μ.real univ = X := by
    simp [μ, S, measureReal_def, Real.volume_Icc, show 2 * X - X = X by ring, hX.le]
  have hmean : (∫ x, B x ∂μ) = AtomSpec.localUniformity F f X H / H := by
    simp only [B, normalizedCorrelation, AtomSpec.localUniformity, μ, S, integral_div]
  refine ⟨measurableSet_Icc.inter hE, ?_, ?_⟩
  · have hm := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x => (hb x).1) hI ε
    have hsub : μ.real E ≤ μ.real {x | ε ≤ B x} :=
      measureReal_mono (fun x hx => (show ε < B x from hx).le)
    have h := (mul_le_mul_of_nonneg_left hsub hε.le).trans hm
    rw [hmean] at h
    unfold exceptionalProportion
    rw [← hμE, div_le_div_iff₀ hX (by positivity : 0 < ε * X * H)]
    have hh := (le_div_iff₀ hH).1 h
    convert mul_le_mul_of_nonneg_right hh hX.le using 1
    ring
  · have hind := (integrable_const (μ := μ) K).indicator hE
    have hp : ∀ x, B x ≤ ε + E.indicator (fun _ => K) x := by
      intro x
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx]
        linarith [(hb x).2]
      · rwa [indicator_of_notMem hx, add_zero, ← not_lt]
    have hupper := integral_mono hI ((integrable_const ε).add hind) hp
    change (∫ x, B x ∂μ) ≤ ∫ x, ε + E.indicator (fun _ => K) x ∂μ at hupper
    rw [hmean, integral_add (integrable_const ε) hind, integral_const,
      integral_indicator_const K hE, smul_eq_mul, smul_eq_mul, hμuniv] at hupper
    unfold normalizedMean exceptionalProportion
    rw [← hμE, mul_comm X H, ← div_div, div_le_iff₀ hX]
    convert hupper using 1
    dsimp [K]
    field_simp

private theorem uniformlyZero_iff {L : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {C : ℝ}
    (hL : IsCutoff L) (hb : ∀ᶠ X in atTop, ∀ H ∈ Icc (L X) X, 0 ≤ a X H ∧ a X H ≤ C) :
    UniformlyZero L a ↔ ∀ δ : ℝ, 0 < δ → ∀ᶠ X in atTop, ∀ H ∈ Icc (L X) X, a X H < δ := by
  have hbd {X : ℝ} (hX : ∀ H ∈ Icc (L X) X, 0 ≤ a X H ∧ a X H ≤ C) :
      BddAbove (a X '' Icc (L X) X) :=
    ⟨C, by rintro _ ⟨H, hH, rfl⟩; exact (hX H hH).2⟩
  constructor
  · intro ht δ hδ
    filter_upwards [hb, (tendsto_order.1 ht).2 δ hδ] with X hX hsup H hH
    exact (le_csSup (hbd hX) ⟨H, hH, rfl⟩).trans_lt hsup
  · intro ht
    apply tendsto_order.2
    constructor
    · intro a₀ ha₀
      filter_upwards [hb, hL.2] with X hX hLX
      have hm : X ∈ Icc (L X) X := ⟨hLX, le_rfl⟩
      exact ha₀.trans_le ((hX X hm).1.trans (le_csSup (hbd hX) ⟨X, hm, rfl⟩))
    · intro δ hδ
      filter_upwards [ht (δ / 2) (by positivity), hL.2] with X hX hLX
      have hs : (a X '' Icc (L X) X).Nonempty := ⟨a X X, X, ⟨hLX, le_rfl⟩, rfl⟩
      exact (csSup_le hs (by rintro _ ⟨H, hH, rfl⟩; exact (hX H hH).le)).trans_lt
        (by linarith)

private theorem eventually_large_lengths {L : ℝ → ℝ} (hL : IsCutoff L) :
    ∀ᶠ X in atTop, ∀ H ∈ Icc (L X) X, 1 ≤ H ∧ H ≤ X := by
  filter_upwards [hL.1.eventually_ge_atTop 1] with X hX H hH
  exact ⟨hX.trans hH.1, hH.2⟩

private theorem normalizer_bound {C H : ℝ} (hC : 0 ≤ C) (hH : 1 ≤ H) :
    C * (1 + 1 / H) ≤ 2 * C := by
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hr : 1 / H ≤ 1 := (div_le_iff₀ hHp).2 (by simpa using hH)
  nlinarith [mul_le_mul_of_nonneg_left hr hC]

private theorem mean_eventually_bounded (F : M.Quotient → ℂ) (f : ArithmeticSequence) {C : ℝ}
    (hF : ∀ z, ‖F z‖ ≤ 1) (hC : 0 ≤ C) (hf : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ C)
    {L : ℝ → ℝ} (hL : IsCutoff L) :
    ∀ᶠ X in atTop, ∀ H ∈ Icc (L X) X,
      0 ≤ normalizedMean F f X H ∧ normalizedMean F f X H ≤ 1 + 2 * C := by
  filter_upwards [eventually_large_lengths hL] with X hX H hH
  obtain ⟨h₁, hHX⟩ := hX H hH
  have hp := zero_lt_one.trans_le h₁
  have h := (measureBounds_conditional F f C hF hC hf X H 1 hp hHX zero_lt_one).2.2
  have hq := pointwise_proportion F f (hp.trans_le hHX) H 1
  exact ⟨mean_nonneg F f (hp.trans_le hHX).le hp.le,
    h.trans (add_le_add_right
      ((mul_le_of_le_one_right (by positivity) hq.2).trans (normalizer_bound hC h₁)) _)⟩

theorem meanIffExceptional_conditional.{a,b} : meanIffExceptionalStatement.{a,b} := by
  intro N k M F f C hF hC hf L hL
  rw [uniformlyZero_iff hL (mean_eventually_bounded F f hF hC hf hL)]
  have hexc (ε : ℝ) : UniformlyZero L (fun X H => exceptionalProportion F f X H ε) ↔
      ∀ δ : ℝ, 0 < δ → ∀ᶠ X in atTop, ∀ H ∈ Icc (L X) X,
        exceptionalProportion F f X H ε < δ := by
    apply uniformlyZero_iff (C := 1) hL
    filter_upwards [eventually_large_lengths hL] with X hX H hH
    exact pointwise_proportion F f (zero_lt_one.trans_le ((hX H hH).1.trans (hX H hH).2)) H ε
  constructor
  · intro hm ε hε
    apply (hexc ε).2
    intro δ hδ
    filter_upwards [hm (ε * δ) (mul_pos hε hδ), eventually_large_lengths hL] with X hX hl H hH
    obtain ⟨h₁, hHX⟩ := hl H hH
    have hp := zero_lt_one.trans_le h₁
    have h := (measureBounds_conditional F f C hF hC hf X H ε hp hHX hε).2.1
    refine h.trans_lt ((div_lt_iff₀ (mul_pos (mul_pos hε (hp.trans_le hHX)) hp)).2 ?_)
    have hh := (div_lt_iff₀ (mul_pos (hp.trans_le hHX) hp)).1 (hX H hH)
    convert hh using 1
    ring
  · intro he δ hδ
    let ε := δ / 2
    let t := ε / (2 * C + 1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    have ht : 0 < t := by dsimp [t]; positivity
    filter_upwards [(hexc ε).1 (he ε hε) t ht, eventually_large_lengths hL] with X hX hl H hH
    obtain ⟨h₁, hHX⟩ := hl H hH
    have hp := zero_lt_one.trans_le h₁
    have h := (measureBounds_conditional F f C hF hC hf X H ε hp hHX hε).2.2
    have hq := pointwise_proportion F f (hp.trans_le hHX) H ε
    calc
      _ ≤ ε + (2 * C + 1) * exceptionalProportion F f X H ε :=
        h.trans (add_le_add_right (mul_le_mul_of_nonneg_right
          ((normalizer_bound hC h₁).trans (by linarith)) hq.1) _)
      _ < ε + (2 * C + 1) * t :=
        add_lt_add_right (mul_lt_mul_of_pos_left (hX H hH) (by positivity)) _
      _ = δ := by dsimp [t, ε]; field_simp; ring

private theorem pair_exceptional (F : M.Quotient → ℂ) (f g : ArithmeticSequence) {C D : ℝ}
    (hF : ∀ z, ‖F z‖ ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ C) (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ D)
    {L : ℝ → ℝ} (hL : IsCutoff L)
    (hm : UniformlyZero L (fun X H => normalizedMean F f X H + normalizedMean F g X H)) :
    ExceptionalVanishes F f L ∧ ExceptionalVanishes F g L := by
  have hbF := mean_eventually_bounded F f hF hC hf hL
  have hbG := mean_eventually_bounded F g hF hD hg hL
  have hb : ∀ᶠ X in atTop, ∀ H ∈ Icc (L X) X,
      0 ≤ normalizedMean F f X H + normalizedMean F g X H ∧
      normalizedMean F f X H + normalizedMean F g X H ≤ (1 + 2 * C) + (1 + 2 * D) :=
    (hbF.and hbG).mono fun X ⟨hXf, hXg⟩ H hH =>
      ⟨add_nonneg (hXf H hH).1 (hXg H hH).1, add_le_add (hXf H hH).2 (hXg H hH).2⟩
  have hsmall := (uniformlyZero_iff hL hb).1 hm
  constructor
  · apply (meanIffExceptional_conditional F f C hF hC hf L hL).1
    apply (uniformlyZero_iff hL hbF).2
    intro δ hδ
    filter_upwards [hsmall δ hδ, hbG] with X hX hXg H hH
    exact (le_add_of_nonneg_right (hXg H hH).1).trans_lt (hX H hH)
  · apply (meanIffExceptional_conditional F g D hF hD hg L hL).1
    apply (uniformlyZero_iff hL hbG).2
    intro δ hδ
    filter_upwards [hsmall δ hδ, hbF] with X hX hXf H hH
    exact (le_add_of_nonneg_left (hXf H hH).1).trans_lt (hX H hH)

private theorem liouville_bound : OneBounded liouville := by
  intro n hn
  simp [liouville, ArithmeticFunction.liouville_apply hn.ne', norm_pow]

private theorem moebius_bound : OneBounded moebius := by
  intro n _
  rw [moebius, Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private theorem weighted_bound {f w : ArithmeticSequence} (hf : OneBounded f) {C : ℝ}
    (hw : ∀ n : ℕ, 0 < n → ‖w n‖ ≤ C) :
    ∀ n : ℕ, 0 < n → ‖f n * w n‖ ≤ C := by
  intro n hn
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf n hn)).trans (hw n hn)

private theorem positive_cutoff {L : ℝ → ℝ} (hL : IsCutoff L) :
    (∀ X : ℝ, 0 < max 1 (L X)) ∧
    Tendsto (fun X => max 1 (L X)) atTop atTop ∧
    (∀ᶠ X in atTop, max 1 (L X) ≤ X) ∧
    (∀ᶠ X in atTop, max 1 (L X) = L X) :=
  ⟨fun _ => zero_lt_one.trans_le (le_max_left _ _),
    tendsto_atTop_mono (fun _ => le_max_right _ _) hL.1,
    (eventually_ge_atTop (1 : ℝ)).and hL.2 |>.mono fun _ h => max_le h.1 h.2,
    (hL.1.eventually_ge_atTop 1).mono fun _ h => max_eq_right h⟩

theorem exceptional_conditional.{a,b}
    (orthogonality : LocalOrthogonalitySpec.localOrthogonalityStatement.{a,b}) :
    exceptionalStatement.{a,b} := by
  intro N k d M B F hF L hL
  obtain ⟨hp, ht, hle, heq⟩ := positive_cutoff hL
  have hm := orthogonality B F hF _ hp ht hle
  apply pair_exceptional F liouville moebius hF.2.2 zero_le_one zero_le_one liouville_bound
    moebius_bound hL
  simp only [UniformlyZero, normalizedMean, ← add_div]
  exact hm.congr' (heq.mono fun X hX => by dsimp only; rw [hX])

theorem periodicExceptional_conditional.{a,b}
    (orthogonality : LocalOrthogonalitySpec.periodicLocalOrthogonalityStatement.{a,b}) :
    periodicExceptionalStatement.{a,b} := by
  intro N k d M B F hF wLiouville wMoebius hLiouville hMoebius L hL
  obtain ⟨C, hC, hwC⟩ := hLiouville.1
  obtain ⟨D, hD, hwD⟩ := hMoebius.1
  obtain ⟨hp, ht, hle, heq⟩ := positive_cutoff hL
  have hm := orthogonality B F hF wLiouville wMoebius hLiouville hMoebius _ hp ht hle
  apply pair_exceptional F _ _ hF.2.2 hC hD
    (weighted_bound liouville_bound hwC) (weighted_bound moebius_bound hwD) hL
  simp only [UniformlyZero, normalizedMean, ← add_div]
  exact hm.congr' (heq.mono fun X hX => by dsimp only; rw [hX])

theorem logPowerCutoff_conditional : logPowerCutoffStatement := by
  intro a ha
  refine ⟨(tendsto_rpow_atTop ha).comp Real.tendsto_log_atTop, ?_⟩
  have h := (isLittleO_log_rpow_rpow_atTop a zero_lt_one).eventuallyLE
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with X hX hp
  simpa only [Real.rpow_one, Real.norm_of_nonneg hp] using (le_abs_self _).trans hX

theorem slowerCutoff_conditional : slowerCutoffStatement := by
  intro L a ha hL hlog
  exact ⟨hL, hlog.and (logPowerCutoff_conditional a ha).2 |>.mono fun _ h => h.1.trans h.2⟩

theorem alternatingCutoff_conditional : alternatingCutoffStatement := by
  classical
  intro A L₁ L₂ h₁ h₂
  constructor
  · apply tendsto_atTop.2
    intro R
    filter_upwards [h₁.1.eventually_ge_atTop R, h₂.1.eventually_ge_atTop R] with X hX₁ hX₂
    by_cases hX : X ∈ A <;> simp [Set.piecewise, hX, hX₁, hX₂]
  · filter_upwards [h₁.2, h₂.2] with X hX₁ hX₂
    by_cases hX : X ∈ A <;> simp [Set.piecewise, hX, hX₁, hX₂]

end

end LocalUniformity.Except

universe v8_closure_26ff79ab709ef093_u0 v8_closure_26ff79ab709ef093_u1
theorem _root_.«LocalUniformity».«Except».«alternatingCutoff» : _root_.«LocalUniformity».«ExceptSpec».«alternatingCutoffStatement» :=
  @_root_.«LocalUniformity».«Except».«alternatingCutoff_conditional»
theorem _root_.«LocalUniformity».«Except».«exceptional» : _root_.«LocalUniformity».«ExceptSpec».«exceptionalStatement».{v8_closure_26ff79ab709ef093_u0, v8_closure_26ff79ab709ef093_u1} :=
  @_root_.«LocalUniformity».«Except».«exceptional_conditional».{v8_closure_26ff79ab709ef093_u0, v8_closure_26ff79ab709ef093_u1} (@_root_.«LocalUniformity».«LocalOrthogonality».«localOrthogonality».{v8_closure_26ff79ab709ef093_u0, v8_closure_26ff79ab709ef093_u1})
theorem _root_.«LocalUniformity».«Except».«logPowerCutoff» : _root_.«LocalUniformity».«ExceptSpec».«logPowerCutoffStatement» :=
  @_root_.«LocalUniformity».«Except».«logPowerCutoff_conditional»
theorem _root_.«LocalUniformity».«Except».«meanIffExceptional» : _root_.«LocalUniformity».«ExceptSpec».«meanIffExceptionalStatement».{v8_closure_26ff79ab709ef093_u0, v8_closure_26ff79ab709ef093_u1} :=
  @_root_.«LocalUniformity».«Except».«meanIffExceptional_conditional».{v8_closure_26ff79ab709ef093_u0, v8_closure_26ff79ab709ef093_u1}
theorem _root_.«LocalUniformity».«Except».«measureBounds» : _root_.«LocalUniformity».«ExceptSpec».«measureBoundsStatement».{v8_closure_26ff79ab709ef093_u0, v8_closure_26ff79ab709ef093_u1} :=
  @_root_.«LocalUniformity».«Except».«measureBounds_conditional».{v8_closure_26ff79ab709ef093_u0, v8_closure_26ff79ab709ef093_u1}
noncomputable def _root_.«LocalUniformity».«Except».«normalizedCorrelation» : _root_.«LocalUniformity».«ExceptSpec».«normalizedCorrelationType».{v8_closure_26ff79ab709ef093_u0, v8_closure_26ff79ab709ef093_u1} :=
  @_root_.«LocalUniformity».«Except».«normalizedCorrelation_conditional».{v8_closure_26ff79ab709ef093_u0, v8_closure_26ff79ab709ef093_u1}
theorem _root_.«LocalUniformity».«Except».«periodicExceptional» : _root_.«LocalUniformity».«ExceptSpec».«periodicExceptionalStatement».{v8_closure_26ff79ab709ef093_u0, v8_closure_26ff79ab709ef093_u1} :=
  @_root_.«LocalUniformity».«Except».«periodicExceptional_conditional».{v8_closure_26ff79ab709ef093_u0, v8_closure_26ff79ab709ef093_u1} (@_root_.«LocalUniformity».«LocalOrthogonality».«periodicLocalOrthogonality».{v8_closure_26ff79ab709ef093_u0, v8_closure_26ff79ab709ef093_u1})
theorem _root_.«LocalUniformity».«Except».«pointwiseBound» : _root_.«LocalUniformity».«ExceptSpec».«pointwiseBoundStatement».{v8_closure_26ff79ab709ef093_u0, v8_closure_26ff79ab709ef093_u1} :=
  @_root_.«LocalUniformity».«Except».«pointwiseBound_conditional».{v8_closure_26ff79ab709ef093_u0, v8_closure_26ff79ab709ef093_u1}
theorem _root_.«LocalUniformity».«Except».«slowerCutoff» : _root_.«LocalUniformity».«ExceptSpec».«slowerCutoffStatement» :=
  @_root_.«LocalUniformity».«Except».«slowerCutoff_conditional»
