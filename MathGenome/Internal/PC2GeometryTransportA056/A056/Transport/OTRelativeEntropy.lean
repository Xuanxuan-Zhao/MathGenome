import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntegralRules
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTRelativeEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDensityVersions
import Mathlib.InformationTheory.KullbackLeibler.KLFun

open MeasureTheory Filter Real InformationTheory
open scoped ENNReal Topology
noncomputable section
namespace A056.OT

theorem relativeEntropy_density : Spec.relativeEntropy_density := by
  intro X _ μ m u hu hn he
  have ha : (μ : Measure X) ≪ (m : Measure X) := he ▸ withDensity_absolutelyContinuous _ _
  obtain ⟨hv, hp, h⟩ := OTEntropy.densityLaw μ _ ha
  have eq := density_unique hv.ennreal_ofReal.aemeasurable hu.ennreal_ofReal (h.trans he.symm)
  unfold relativeEntropy entropyAgainst
  rw [ite_eq_left ha]
  apply A056.OT.integral_congr_ae
  filter_upwards [eq, hn] with x hx hnx
  have hh := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_ofReal (hp x), ENNReal.toReal_ofReal hnx] at hh
  rw [hh]

variable {X : Type*} [MeasurableSpace X] {μ m : ProbabilityMeasure X} {u f : X → ℝ}

private lemma weighted (hu : Measurable u) (hn : ∀ x, 0 ≤ u x)
    (he : (m : Measure X).withDensity (fun x => ENNReal.ofReal (u x)) = (μ : Measure X))
    (hf : Integrable f (μ : Measure X)) :
    Integrable (fun x => u x * f x) (m : Measure X) ∧
    (∫ x, u x * f x ∂(m : Measure X)) = ∫ x, f x ∂(μ : Measure X) := by
  constructor
  · rw [← he, integrable_withDensity_iff hu.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
    simpa only [ENNReal.toReal_ofReal (hn _), mul_comm] using hf
  · rw [density_real_integral hu.ennreal_ofReal.aemeasurable he]
    simp only [ENNReal.toReal_ofReal (hn _)]

private lemma entropy_kl (hu : Measurable u) (hn : ∀ x, 0 ≤ u x)
    (he : (m : Measure X).withDensity (fun x => ENNReal.ofReal (u x)) = (μ : Measure X)) :
    relativeEntropy μ m = integral (m : Measure X) (fun x => ↑(klFun (u x))) := by
  have hw := weighted hu hn he (integrable_const (μ := (μ : Measure X)) (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, one_smul] at hw
  have hi : Integrable (fun x => 1 - u x) (m : Measure X) := (integrable_const (μ := (m : Measure X)) (1 : ℝ)).sub hw.1
  have ha : Admissible (m : Measure X) (fun x => ↑(1 - u x)) :=
    ⟨(measurable_const.sub hu).coe_real_ereal, fun _ => EReal.coe_ne_bot _, hi.neg.lintegral_lt_top⟩
  have hb : Admissible (m : Measure X) (fun x => ↑(u x * log (u x))) := by
    apply (integral_shift (b := -1) (hu.mul hu.log).coe_real_ereal ?_).1
    intro x
    apply EReal.coe_le_coe_iff.mpr
    have := klFun_nonneg (hn x)
    rw [klFun_apply] at this
    change -1 ≤ u x * log (u x)
    linarith [hn x]
  rw [relativeEntropy_density μ m hu.aemeasurable (Eventually.of_forall hn) he]
  have eq := (integral_add hb ha).2
  rw [integral_real hi, integral_sub (integrable_const _) hw.1, hw.2, integral_const,
    probReal_univ, one_smul, sub_self, EReal.coe_zero, add_zero] at eq
  rw [← eq]
  congr 1
  ext x
  rw [← EReal.coe_add, klFun_apply, add_sub_assoc]

private def score (a t : ℝ) := a * t + 1 - exp t

private lemma score_le {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : score a t ≤ klFun a := by
  unfold score
  rw [klFun_apply]
  rcases ha.eq_or_lt with h|h
  · subst a
    linarith [exp_pos t]
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (t - log a)) h.le
  rw [exp_sub, exp_log h, div_mul_cancel₀ _ h.ne'] at hh
  linarith

private lemma test_int (m : ProbabilityMeasure X) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Integrable f (m : Measure X) ∧ Integrable (fun x => exp (f x)) (m : Measure X) := by
  obtain ⟨C,hC⟩ := hb
  exact ⟨Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x),
    Integrable.of_bound hf.exp.aestronglyMeasurable (exp C) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (hC x)))⟩

private lemma score_int (hu : Measurable u) (hn : ∀ x, 0 ≤ u x)
    (he : (m : Measure X).withDensity (fun x => ENNReal.ofReal (u x)) = (μ : Measure X))
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) (c : ℝ) :
    integral (m : Measure X) (fun x => ↑(score (u x) (f x - c))) =
      (((∫ x, f x ∂(μ : Measure X)) - c + 1 -
        (∫ x, exp (f x) ∂(m : Measure X)) / exp c : ℝ) : EReal) := by
  have h := (test_int μ hf hb).1
  have h' := (test_int m hf hb).2
  have hw := weighted hu hn he (f := fun x => f x - c) (h.sub (integrable_const c))
  have hi : Integrable (fun x => u x * (f x - c) + 1) (m : Measure X) :=
    hw.1.add (integrable_const _)
  simp only [score, exp_sub]
  rw [integral_real (f := fun x => u x * (f x - c) + 1 - exp (f x) / exp c)
    (hi.sub (h'.div_const _)), integral_sub hi (h'.div_const _), integral_div,
    MeasureTheory.integral_add hw.1 (integrable_const _), hw.2, integral_sub h (integrable_const _)]
  simp

private def trunc (n : ℕ) (a : ℝ) : ℝ :=
  if a = 0 then -(n : ℝ) else if |log a| ≤ n then log a else 0

private lemma trunc_test (hu : Measurable u) (n : ℕ) :
    Measurable (fun x => trunc n (u x)) ∧ ∃ C : ℝ, ∀ x, |trunc n (u x)| ≤ C := by
  unfold trunc
  refine ⟨Measurable.ite (measurableSet_eq_fun hu measurable_const) measurable_const
    (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hu.log) measurable_const) hu.log measurable_const),
    n, fun x => ?_⟩
  split_ifs <;> simp_all

private lemma trunc_pos (a : ℝ) (ha : 0 ≤ a) (n : ℕ) : 0 ≤ score a (trunc n a) := by
  unfold trunc score
  split_ifs with h h'
  · subst a
    simp only [zero_mul, zero_add, sub_nonneg]
    exact exp_le_one_iff.mpr (by simp)
  · rw [exp_log (ha.lt_of_ne (Ne.symm h))]
    exact klFun_nonneg ha
  · simp

private lemma trunc_lim (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n => score a (trunc n a)) atTop (𝓝 (klFun a)) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    have ht : Tendsto (fun n : ℕ => exp (-(n : ℝ))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    simpa [score, trunc, klFun_apply] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |log a|)] with n hn
    simp [trunc, h.ne', hn, score, exp_log h, klFun_apply]

private def value (μ m : ProbabilityMeasure X) (f : X → ℝ) : EReal :=
  (((∫ x, f x ∂(μ : Measure X)) - log (∫ x, exp (f x) ∂(m : Measure X)) : ℝ) : EReal)

private lemma upper (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    value μ m f ≤ relativeEntropy μ m := by
  by_cases ha : (μ : Measure X) ≪ (m : Measure X)
  · obtain ⟨hu, hn, he⟩ := OTEntropy.densityLaw μ _ ha
    let z := ∫ x, exp (f x) ∂(m : Measure X)
    have hz : 0 < z := integral_exp_pos (test_int m hf hb).2
    have hi := score_int hu hn he hf hb (log z)
    rw [exp_log hz, show (∫ x, exp (f x) ∂(m : Measure X)) / z = 1 from div_self hz.ne',
      add_sub_cancel_right] at hi
    rw [entropy_kl hu hn he]
    refine hi.ge.trans (integral_mono_ae ?_)
    exact Eventually.of_forall fun x => EReal.coe_le_coe_iff.mpr (score_le (hn x) _)
  · simp [relativeEntropy, entropyAgainst, ha]

private lemma lower_ac (hu : Measurable u) (hn : ∀ x, 0 ≤ u x)
    (he : (m : Measure X).withDensity (fun x => ENNReal.ofReal (u x)) = (μ : Measure X))
    {B : EReal} (hB : ∀ f : X → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      value μ m f ≤ B) : relativeEntropy μ m ≤ B := by
  have h0 : 0 ≤ B := by
    simpa [value] using hB (fun _ => 0) measurable_const ⟨0, by simp⟩
  let F (n : ℕ) (x : X) := ENNReal.ofReal (score (u x) (trunc n (u x)))
  have hm : ∀ n, Measurable (F n) := by
    intro n
    have ht := (trunc_test hu n).1
    exact (((hu.mul ht).add measurable_const).sub ht.exp).ennreal_ofReal
  have hlim (x : X) : liminf (fun n => F n x) atTop = ENNReal.ofReal (klFun (u x)) :=
    (ENNReal.tendsto_ofReal (trunc_lim (u x) (hn x))).liminf_eq
  have hfat := lintegral_liminf_le (μ := (m : Measure X)) (u := atTop) hm
  simp_rw [hlim] at hfat
  rw [entropy_kl hu hn he, integral_nonneg_part (Eventually.of_forall fun x =>
    EReal.coe_nonneg.mpr (klFun_nonneg (hn x)))]
  refine le_trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hfat) ?_
  suffices liminf (fun n => ∫⁻ x, F n x ∂(m : Measure X)) atTop ≤ B.toENNReal by
    exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr this).trans_eq (EReal.coe_toENNReal h0)
  refine liminf_le_of_le (h := ?_)
  intro b hb
  obtain ⟨n, hn'⟩ := hb.exists
  apply hn'.trans
  obtain ⟨ht, ht'⟩ := trunc_test hu n
  have hi := score_int hu hn he ht ht' 0
  simp only [sub_zero, exp_zero, div_one] at hi
  rw [integral_nonneg_part (Eventually.of_forall fun x =>
    EReal.coe_nonneg.mpr (trunc_pos _ (hn x) n))] at hi
  have hv := hB _ ht ht'
  have hz := log_le_sub_one_of_pos (integral_exp_pos (test_int m ht ht').2)
  have hle := hi.le.trans (le_trans (b := value μ m (fun x => trunc n (u x)))
    (EReal.coe_le_coe_iff.mpr (by linarith)) hv)
  simpa only [EReal.toENNReal_coe, EReal.real_coe_toENNReal, F] using EReal.toENNReal_le_toENNReal hle

private lemma lower {B : EReal} (hB : ∀ f : X → ℝ, Measurable f →
    (∃ C : ℝ, ∀ x, |f x| ≤ C) → value μ m f ≤ B) : relativeEntropy μ m ≤ B := by
  by_cases htop : B = ⊤
  · exact htop ▸ le_top
  have ha : (μ : Measure X) ≪ (m : Measure X) := by
    apply Measure.AbsolutelyContinuous.mk
    intro s hs hms
    by_contra hμs
    apply htop
    refine (EReal.eq_top_iff_forall_lt B).mpr ?_
    intro y
    have hp : 0 < (μ : Measure X).real s :=
      ENNReal.toReal_pos hμs (measure_ne_top _ _)
    let c := (y + 1) / (μ : Measure X).real s
    let g := s.indicator (fun _ => c)
    have hg : Measurable g := measurable_const.indicator hs
    have hb : ∃ C : ℝ, ∀ x, |g x| ≤ C := by
      refine ⟨|c|, fun x => ?_⟩
      by_cases hx : x ∈ s <;> simp [g, hx]
    have he : (∫ x, exp (g x) ∂(m : Measure X)) = ∫ _ : X, (1 : ℝ) ∂(m : Measure X) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hms] with x hx
      simp [g, hx]
    refine lt_of_lt_of_le ?_ (hB g hg hb)
    unfold value
    rw [he, integral_indicator_const c hs, smul_eq_mul, mul_div_cancel₀ _ hp.ne']
    apply EReal.coe_lt_coe_iff.mpr
    simp
  obtain ⟨hu, hn, he⟩ := OTEntropy.densityLaw μ _ ha
  exact lower_ac hu hn he hB

theorem relativeEntropy_borel : Spec.relativeEntropy_borel := by
  intro X _ μ m
  apply le_antisymm
  · apply lower
    intro f hf hb
    exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hb le_rfl))
  · exact iSup_le fun _ => iSup_le fun hf => iSup_le fun hb => upper hf hb

theorem relativeEntropy_nonneg : Spec.relativeEntropy_nonneg := by
  intro X _ μ m
  simpa [value] using upper (μ := μ) (m := m) (f := fun _ => 0)
    measurable_const ⟨0, by simp⟩

theorem relativeEntropy_self : Spec.relativeEntropy_self := by
  intro X _ m
  rw [relativeEntropy_density m m (u := fun _ => 1) aemeasurable_const
    (Eventually.of_forall fun _ => zero_le_one) (by simp)]
  simp [integral]

end A056.OT
