import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.MixedConvolution
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.VectorFeffermanStein
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.HardyLittlewood

noncomputable section
open MeasureTheory Metric
open scoped ENNReal NNReal
open Specs.AN06.Fourier Specs.AN06.Maximal
open Specs.JointAnalysis.AN11.MixedConvolution
namespace JointAnalysis.AN11.MixedConvolution
variable {d : ℕ} {C L : ℝ} {p q : ℝ≥0∞}

private theorem shells (hd : 0 < d) (hc : 0 ≤ C) (hl : (d : ℝ) < L) :
    ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ (j : ℕ) (f : Euclidean d → ℂ), Measurable f → ∀ (x : Euclidean d),
      applyKernel C L j (fun y => ‖f y‖ₑ) x ≤ A * centeredBallMaximal f x := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  let r := (2 : ℝ)^(-L) * (2 : ℝ)^d
  have hr : 0 ≤ r := by unfold r; positivity
  have hr1 : ENNReal.ofReal r < 1 := by
    rw [ENNReal.ofReal_lt_one]
    unfold r
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let V := volume (ball (0 : Euclidean d) 1)
  refine ⟨(∑' n : ℕ, ENNReal.ofReal r ^ n) * (ENNReal.ofReal (C * 2^d) * V), ?_, ?_⟩
  · rw [ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr1))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_ball_lt_top))
  intro j f hf x
  let a := (2 : ℝ)^j
  have ha : 0 < a := by unfold a; positivity
  let R (n : ℕ) := (2 : ℝ)^(n+1) / a
  have hR (n) : 0 < R n := by unfold R; positivity
  let w (n : ℕ) := C * a^d * ((2 : ℝ)^n)^(-L)
  have hw (n) : 0 ≤ w n := by unfold w; positivity
  let t (n : ℕ) (y : Euclidean d) :=
    ENNReal.ofReal (w n) * (ball x (R n)).indicator (fun z => ‖f z‖ₑ) y
  have hpt (y : Euclidean d) :
      kernel C L j (x-y) * ‖f y‖ₑ ≤ ∑' n, t n y := by
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near
      (show 1 ≤ 1 + a * ‖x-y‖ by simp [mul_nonneg ha.le]) (by norm_num : (1:ℝ) < 2)
    have hy : y ∈ ball x (R n) := by
      rw [mem_ball, dist_comm, dist_eq_norm]
      apply (lt_div_iff₀ ha).2
      linarith
    refine le_trans ?_ (ENNReal.le_tsum (f := fun n => t n y) n)
    unfold t
    rw [Set.indicator_of_mem hy]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hn
      (by have : (0:ℝ) ≤ d := by positivity
          linarith)) (by positivity)
  have he (n : ℕ) : w n * (R n)^d = r^n * (C * 2^d) := by
    unfold w R r
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (n:ℝ),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), div_pow, pow_succ, mul_pow,
      ← pow_mul (2:ℝ) n d, mul_comm n d, pow_mul, mul_pow]
    field_simp
  unfold applyKernel
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_tsum (f := t) (fun n => ?_), ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_right]
  · apply ENNReal.tsum_le_tsum
    intro n
    unfold t
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_ball]
    have hb : (∫⁻ y in ball x (R n), ‖f y‖ₑ) ≤
        centeredBallMaximal f x * volume (ball x (R n)) := by
      apply (ENNReal.div_le_iff (measure_ball_pos volume x (hR n)).ne'
        (measure_ball_lt_top).ne).mp
      exact le_iSup_of_le (R n) (le_iSup_of_le (hR n) le_rfl)
    refine (mul_le_mul_right hb _).trans ?_
    rw [Measure.addHaar_ball volume x (hR n).le, finrank_euclideanSpace_fin,
      ← mul_assoc (ENNReal.ofReal r ^ n) _ V, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr n), ← he,
      ENNReal.ofReal_mul (hw n)]
    exact le_of_eq (by unfold V; ac_rfl)
  · exact (measurable_const.mul ((hf.enorm).indicator measurableSet_ball)).aemeasurable

private theorem km (j : ℕ) : Measurable (kernel (d := d) C L j) := by
  unfold kernel
  fun_prop

private theorem am (j : ℕ) {f : Euclidean d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (applyKernel C L j f) := by
  apply Measurable.lintegral_prod_right
  exact ((km j).comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd)

private theorem seqFinite (hq : 0 < q) (ht : q < ∞) (u : ℕ → ℝ≥0∞) :
    eLpNorm u q Measure.count = (∑' j, u j ^ q.toReal) ^ (1 / q.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq.ne' ht.ne
    (measurable_of_countable u).aestronglyMeasurable, lintegral_count]
  simp only [enorm_eq_self]

private theorem seqTop (u : ℕ → ℝ≥0∞) :
    eLpNorm u ∞ Measure.count = ⨆ j, u j := by
  rw [eLpNorm_exponent_top (measurable_of_countable u).aestronglyMeasurable,
    eLpNormEssSup_count]
  simp only [enorm_eq_self]

private theorem seqOne (u : ℕ → ℝ≥0∞) :
    eLpNorm u 1 Measure.count = ∑' j, u j := by
  simp [seqFinite zero_lt_one ENNReal.one_lt_top]

private theorem sm (hq : 0 < q) {u : ℕ → Euclidean d → ℝ≥0∞} (hu : ∀ j, Measurable (u j)) :
    Measurable (fun x => eLpNorm (fun j => u j x) q Measure.count) := by
  rcases eq_or_lt_of_le (le_top : q ≤ ∞) with rfl|ht
  · simp_rw [seqTop]
    exact .iSup hu
  simp_rw [seqFinite hq ht]
  exact (Measurable.tsum fun j => (hu j).pow_const _).pow_const _

private theorem normFormula (hp : 0 < p) (ht : p < ∞) {f : Euclidean d → ℝ≥0∞}
    (hf : Measurable f) :
    eLpNorm f p volume = (∫⁻ x, f x ^ p.toReal) ^ (1 / p.toReal) := by
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp.ne' ht.ne hf.aestronglyMeasurable,
    enorm_eq_self]

private theorem moment (hp : 0 < p) (ht : p < ∞) {f : Euclidean d → ℝ≥0∞}
    (hf : Measurable f) (hb : eLpNorm f p volume < ∞) :
    (∫⁻ x, f x ^ p.toReal) < ∞ := by
  simpa only [enorm_eq_self] using
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp.ne' ht.ne hf.aestronglyMeasurable).mp hb

private theorem realGt (hp : 1 < p) (ht : p < ∞) : 1 < p.toReal := by
  simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht.ne).mpr hp

private theorem scale {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ≥0∞} {A : ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, f x ≤ A * g x) : eLpNorm f p μ ≤ A * eLpNorm g p μ := by
  rw [← eLpNorm_const_mul_ennreal hg.aestronglyMeasurable]
  exact eLpNorm_mono_enorm hf.aestronglyMeasurable (by simpa only [enorm_eq_self])

private theorem scalar (hd : 0 < d) (hc : 0 ≤ C) (hl : (d : ℝ) < L)
    (hp : 1 < p) (ht : p < ∞) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ f : Euclidean d → ℝ≥0∞, Measurable f →
      eLpNorm f p volume < ∞ → ∃ M : Euclidean d → ℝ≥0∞, Measurable M ∧
      eLpNorm M p volume ≤ B * eLpNorm f p volume ∧ ∀ j x, applyKernel C L j f x ≤ M x := by
  obtain ⟨A,hA,hs⟩ := shells hd hc hl
  obtain ⟨D,hD⟩ := AN06.Maximal.centeredBallMaximal_strong_finite d hd _ (realGt hp ht)
  refine ⟨A * D, ENNReal.mul_lt_top hA ENNReal.coe_lt_top, ?_⟩
  intro f hf hb
  have hp0 := zero_lt_one.trans hp
  let g (x) : ℂ := (f x).toReal
  have hg : Measurable g := by unfold g; fun_prop
  have he : (fun x => ‖g x‖ₑ) =ᵐ[volume] f := by
    filter_upwards [ae_lt_top (hf.pow_const _) (moment hp0 ht hf hb).ne] with x hx
    have hx' := (ENNReal.rpow_lt_top_iff_of_pos (zero_lt_one.trans (realGt hp ht))).mp hx
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx'.ne]
  have hn : eLpNorm g p volume = eLpNorm f p volume := by
    rw [← eLpNorm_congr_ae he, eLpNorm_enorm g hg.aestronglyMeasurable]
  have hm : Measurable (centeredBallMaximal g) := AN06.Maximal.centeredBallMaximal_measurable d hd g
  refine ⟨fun x => A * centeredBallMaximal g x, measurable_const.mul hm, ?_, ?_⟩
  · rw [eLpNorm_const_mul_ennreal hm.aestronglyMeasurable, mul_assoc, normFormula hp0 ht hm]
    have hg' : MemLp g (ENNReal.ofReal p.toReal) volume := by
      rw [ENNReal.ofReal_toReal ht.ne]
      exact hn.trans_lt hb
    have h := (hD g hg').1
    rw [ENNReal.ofReal_toReal ht.ne, hn] at h
    exact mul_le_mul_right h _
  intro j x
  refine le_trans (le_of_eq ?_) (hs j g hg x)
  apply lintegral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

private theorem dual (hp : 1 < p) (ht : p < ∞)
    {v : ℝ} (hv : p.toReal.HolderConjugate v)
    {G : Euclidean d → ℝ≥0∞} (hG : Measurable G) {K : ℝ≥0∞}
    (h : ∀ w : Euclidean d → ℝ≥0∞, Measurable w →
      (∫⁻ x, w x ^ v) < ∞ → (∫⁻ x, G x * w x) ≤ K * (∫⁻ x, w x ^ v) ^ (1 / v)) :
    eLpNorm G p volume ≤ K := by
  classical
  let μ : Measure (Euclidean d) := volume
  let t (n : ℕ) := (spanningSets μ n).indicator (fun x => min (G x ^ p.toReal) (n : ℝ≥0∞))
  have tm n : Measurable (t n) :=
    ((hG.pow_const _).min measurable_const).indicator (measurableSet_spanningSets μ n)
  have tle n x : t n x ≤ G x ^ p.toReal :=
    by by_cases hx : x ∈ spanningSets μ n <;> simp [t, hx]
  have mono : Monotone t := by
    intro m n hmn x
    by_cases hx : x ∈ spanningSets μ m
    · simp only [t, Set.indicator_of_mem hx, Set.indicator_of_mem (monotone_spanningSets μ hmn hx)]
      exact min_le_min le_rfl (by exact_mod_cast hmn)
    · simp [t, Set.indicator_of_notMem hx]
  have eq (x) : G x ^ p.toReal = ⨆ n, t n x := by
    refine le_antisymm ?_ (iSup_le fun n => tle n x)
    rw [← inf_top_eq (G x ^ p.toReal), ← ENNReal.iSup_natCast, inf_iSup_eq]
    refine iSup_le fun n => le_iSup_of_le (max n (spanningSetsIndex μ x)) ?_
    unfold t
    rw [Set.indicator_of_mem (mem_spanningSets_of_index_le μ x (le_max_right _ _))]
    exact min_le_min le_rfl (Nat.cast_le.mpr (le_max_left _ _))
  rw [normFormula (zero_lt_one.trans hp) ht hG]
  simp_rw [eq]
  rw [lintegral_iSup tm mono]
  refine ((ENNReal.orderIsoRpow _ (one_div_pos.mpr hv.pos)).map_iSup _).le.trans ?_
  apply iSup_le
  intro n
  let A := ∫⁻ x, t n x
  change A ^ (1 / p.toReal) ≤ K
  have ha : A < ∞ := by
    unfold A t
    rw [lintegral_indicator (measurableSet_spanningSets μ n)]
    refine (lintegral_mono (g := fun _ => (n : ℝ≥0∞)) (fun _ => min_le_right _ _)).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (by finiteness) (measure_spanningSets_lt_top μ n)
  by_cases hz : A = 0
  · rw [hz, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hv.pos)]
    exact bot_le
  have hv0 := one_div_pos.mpr hv.symm.pos
  let w (x) := t n x ^ (1 / v)
  have hw : (∫⁻ x, w x ^ v) = A := by
    simp only [w, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hv.symm.pos.ne', ENNReal.rpow_one, A]
  have hh := h w ((tm n).pow_const _) (hw.trans_lt ha)
  rw [hw] at hh
  have hh' : A ≤ K * A ^ (1 / v) := by
    refine le_trans (lintegral_mono fun x => ?_) hh
    have hx := ENNReal.rpow_le_rpow (tle n x) (one_div_pos.mpr hv.pos).le
    rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hv.pos.ne', ENNReal.rpow_one] at hx
    refine le_trans ?_ (mul_le_mul_left hx (w x))
    unfold w
    rw [← ENNReal.rpow_add_of_nonneg _ _ (inv_nonneg.mpr hv.nonneg) hv0.le,
      one_div, hv.inv_add_inv_eq_one, ENNReal.rpow_one]
  have hh'' := (ENNReal.div_le_iff
    (mt (ENNReal.rpow_eq_zero_iff_of_pos hv0).mp hz)
    ((ENNReal.rpow_lt_top_iff_of_pos hv0).mpr ha).ne).mpr hh'
  rwa [show 1 / p.toReal = 1 - 1 / v by
    rw [eq_sub_iff_add_eq]; simpa only [one_div] using hv.inv_add_inv_eq_one,
    ENNReal.rpow_sub _ _ hz ha.ne, ENNReal.rpow_one]

private theorem reflectKernel (j : ℕ) {f w : Euclidean d → ℝ≥0∞}
    (hf : Measurable f) (hw : Measurable w) :
    (∫⁻ x, applyKernel C L j f x * w x) = ∫⁻ y, f y * applyKernel C L j w y := by
  let b (x y : Euclidean d) := kernel C L j (x-y) * f y * w x
  have hb : Measurable (Function.uncurry b) :=
    (((km j).comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd)).mul
      (hw.comp measurable_fst)
  refine Eq.trans ?_ ((lintegral_lintegral_swap (μ := volume) (ν := volume) (f := b) hb.aemeasurable).trans ?_)
  · apply lintegral_congr
    intro x
    exact (lintegral_mul_const (w x)
      (((km j).comp (measurable_const.sub measurable_id)).mul hf)).symm
  apply lintegral_congr
  intro y
  unfold applyKernel
  rw [← lintegral_const_mul (f y) (f := fun x => kernel C L j (y-x) * w x) (((km j).comp (measurable_const.sub measurable_id)).mul hw)]
  apply lintegral_congr
  intro x
  simp only [b, kernel, norm_sub_rev x y]
  ac_rfl

private def Estimate (d : ℕ) (C L : ℝ) (p q : ℝ≥0∞) : Prop :=
  ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ g : ℕ → Euclidean d → ℂ, (∀ j, Measurable (g j)) →
    mixed p q (fun j y => ‖g j y‖ₑ) < ∞ →
    mixed p q (fun j => applyKernel C L j (fun y => ‖g j y‖ₑ)) ≤
      B * mixed p q (fun j y => ‖g j y‖ₑ)

private theorem atOne (hd : 0 < d) (hc : 0 ≤ C) (hl : (d : ℝ) < L)
    (hp : 1 < p) (ht : p < ∞) : Estimate d C L p 1 := by
  let v := p.toReal.conjExponent
  have hv : p.toReal.HolderConjugate v := .conjExponent (realGt hp ht)
  have hv1 : 1 < ENNReal.ofReal v := ENNReal.one_lt_ofReal.mpr hv.symm.lt
  obtain ⟨B,hB,h⟩ := scalar hd hc hl hv1 ENNReal.ofReal_lt_top
  refine ⟨B,hB,?_⟩
  intro g hg hb
  let f (j : ℕ) (x) := ‖g j x‖ₑ
  let u (j) := applyKernel C L j (f j)
  have hf (j) : Measurable (f j) := (hg j).enorm
  have hu (j) : Measurable (u j) := am j (hf j)
  have hF : Measurable (fun x => ∑' j, f j x) := Measurable.tsum hf
  unfold mixed at hb ⊢
  simp_rw [seqOne] at hb ⊢
  apply dual hp ht hv (Measurable.tsum hu)
  intro w hw hwv
  have he : eLpNorm w (ENNReal.ofReal v) volume = (∫⁻ x, w x ^ v) ^ (1/v) := by
    rw [normFormula (zero_lt_one.trans hv1) ENNReal.ofReal_lt_top hw,
      ENNReal.toReal_ofReal hv.symm.nonneg]
  obtain ⟨M,hm,hmB,hM⟩ := h w hw (he.trans_lt
    ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hv.symm.pos)).mpr hwv))
  rw [he] at hmB
  have hpair (j) : (∫⁻ x, u j x * w x) ≤ ∫⁻ x, f j x * M x := by
    unfold u
    rw [reflectKernel j (hf j) hw]
    exact lintegral_mono fun x => mul_le_mul_right (hM j x) _
  calc
    _ ≤ ∫⁻ x, (∑' j, f j x) * M x := by
      simp_rw [← ENNReal.tsum_mul_right]
      rw [lintegral_tsum (f := fun j x => u j x * w x)
        (fun j => ((hu j).mul hw).aemeasurable),
        lintegral_tsum (f := fun j x => f j x * M x) (fun j => ((hf j).mul hm).aemeasurable)]
      exact ENNReal.tsum_le_tsum hpair
    _ ≤ _ := by
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hv hF.aemeasurable hm.aemeasurable
      rw [← normFormula (zero_lt_one.trans hp) ht hF] at hh
      rw [normFormula (zero_lt_one.trans hv1) ENNReal.ofReal_lt_top hm,
        ENNReal.toReal_ofReal hv.symm.nonneg] at hmB
      refine (hh.trans (mul_le_mul_right hmB _)).trans (le_of_eq ?_)
      unfold f
      ac_rfl

private theorem atTop (hd : 0 < d) (hc : 0 ≤ C) (hl : (d : ℝ) < L)
    (hp : 1 < p) (ht : p < ∞) : Estimate d C L p ∞ := by
  obtain ⟨B,hB,h⟩ := scalar hd hc hl hp ht
  refine ⟨B,hB,?_⟩
  intro g hg hb
  unfold mixed at hb ⊢
  simp_rw [seqTop] at hb ⊢
  obtain ⟨M,hm,hmB,hM⟩ := h _ (.iSup fun j => (hg j).enorm) hb
  have hu : Measurable (fun x => ⨆ j, applyKernel C L j (fun y => ‖g j y‖ₑ) x) :=
    .iSup fun j => am j (hg j).enorm
  refine le_trans (eLpNorm_mono_enorm hu.aestronglyMeasurable ?_) hmB
  intro x
  simp only [enorm_eq_self]
  exact iSup_le fun j => le_trans
    (lintegral_mono fun y => mul_le_mul_right (le_iSup (fun i => ‖g i y‖ₑ) j) _) (hM j x)

private theorem interior (hd : 0 < d) (hc : 0 ≤ C) (hl : (d : ℝ) < L)
    (hp : 1 < p) (ht : p < ∞) (hq : 1 < q) (hq' : q < ∞) : Estimate d C L p q := by
  obtain ⟨A,hA,hs⟩ := shells hd hc hl
  obtain ⟨B,hB⟩ := AN06.Maximal.vectorFeffermanStein.2.2.1 d hd _ _
    (realGt hp ht) (realGt hq hq')
  refine ⟨A * B, ENNReal.mul_lt_top hA ENNReal.coe_lt_top, ?_⟩
  intro g hg hb
  have hp0 := zero_lt_one.trans hp
  have hq0 := zero_lt_one.trans hq
  let f (j : ℕ) (x) := ‖g j x‖ₑ
  let m (j) := centeredBallMaximal (g j)
  have hf (j) : Measurable (f j) := (hg j).enorm
  have hm (j) : Measurable (m j) := AN06.Maximal.centeredBallMaximal_measurable d hd _
  have hmoment := moment hp0 ht (sm hq0 hf) hb
  simp_rw [seqFinite hq0 hq'] at hmoment
  have hfs := (hB g (fun j => (hg j).aemeasurable) hmoment).2.2
  rw [mul_assoc]
  refine le_trans (b := A * mixed p q m) ?_ ?_
  · apply scale (sm hq0 (fun j => am j (hf j))) (sm hq0 hm)
    intro x
    exact scale (measurable_of_countable _) (measurable_of_countable _)
      (fun j => hs j _ (hg j) x)
  apply mul_le_mul_right
  unfold mixed
  rw [normFormula hp0 ht (sm hq0 hm), normFormula hp0 ht (sm hq0 hf)]
  simp_rw [seqFinite hq0 hq']
  exact hfs

private theorem dimZero (C L : ℝ) (hq : 1 ≤ q) : Estimate 0 C L p q := by
  let V := volume (Set.univ : Set (Euclidean 0))
  have hV : V < ∞ := by
    refine lt_of_le_of_lt (measure_mono ?_) (measure_ball_lt_top (x := (0 : Euclidean 0)) (r := 1))
    intro x _
    rw [Subsingleton.elim x 0]
    exact mem_ball_self one_pos
  refine ⟨ENNReal.ofReal C * V, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV, ?_⟩
  intro g hg _
  have hq0 := zero_lt_one.trans_le hq
  apply scale (sm hq0 (fun j => am j (hg j).enorm)) (sm hq0 (fun j => (hg j).enorm))
  intro x
  apply scale (measurable_of_countable _) (measurable_of_countable _)
  intro j
  have he (y : Euclidean 0) :
      kernel C L j (x-y) * ‖g j y‖ₑ = ENNReal.ofReal C * ‖g j x‖ₑ := by
    rw [Subsingleton.elim y x]
    simp [kernel]
  unfold applyKernel
  simp_rw [he]
  rw [lintegral_const]
  exact le_of_eq (by unfold V; ac_rfl)

private theorem estimate (d : ℕ) (hc : 0 ≤ C) (hl : (d : ℝ) < L)
    (hp : 1 < p) (ht : p < ∞) (hq : 1 ≤ q) : Estimate d C L p q := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · exact dimZero C L hq
  rcases hq.eq_or_lt with rfl|hq
  · exact atOne hd hc hl hp ht
  rcases eq_or_lt_of_le (le_top : q ≤ ∞) with rfl|hq'
  · exact atTop hd hc hl hp ht
  exact interior hd hc hl hp ht hq hq'

open Specs.JointAnalysis.AN11.Arrays Specs.FourierAN06.Scales

/-- Uniform diagonal convolution bound, including both sequence endpoints. -/
theorem bound : boundType := by
  intro d C L hc hl p q hp ht hq
  obtain ⟨B,hB,h⟩ := estimate d hc hl hp ht hq
  refine ⟨B,hB,?_⟩
  intro g hb
  let f (j : ℕ) := (Lp.aestronglyMeasurable (g j)).mk (g j)
  have hf (j) : Measurable (f j) := (Lp.aestronglyMeasurable (g j)).measurable_mk
  have he (j) : ⇑(g j) =ᵐ[volume] f j := (Lp.aestronglyMeasurable (g j)).ae_eq_mk
  have hn : fNormValue 0 p q g = mixed p q (fun j y => ‖f j y‖ₑ) := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_all_iff.mpr he] with x hx
    simp [dyadicWeight, hx]
  have ha (j : ℕ) : applyKernel C L j (fun y => ‖g j y‖ₑ) =
      applyKernel C L j (fun y => ‖f j y‖ₑ) := by
    funext x
    apply lintegral_congr_ae
    filter_upwards [he j] with y hy
    rw [hy]
  simp_rw [ha, hn]
  exact h f hf (hn ▸ hb)

end JointAnalysis.AN11.MixedConvolution
