import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApEntropyDefs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
open scoped ENNReal BigOperators

namespace OrdinaryV89

abbrev IsProbabilityVector := @ApEntropyDefsSpec.IsProbabilityVector
noncomputable abbrev letterLaw := @ApEntropyDefsSpec.letterLaw
noncomputable abbrev conditionalLaw := @ApEntropyDefsSpec.conditionalLaw
noncomputable abbrev entropy := @ApEntropyDefsSpec.entropy
noncomputable abbrev entropyReal := @ApEntropyDefsSpec.entropyReal
noncomputable abbrev letterEntropy := @ApEntropyDefsSpec.letterEntropy
noncomputable abbrev letterEntropyReal := @ApEntropyDefsSpec.letterEntropyReal
noncomputable abbrev conditionalEntropy := @ApEntropyDefsSpec.conditionalEntropy
noncomputable abbrev conditionalEntropyReal := @ApEntropyDefsSpec.conditionalEntropyReal
abbrev Covers := @ApEntropyDefsSpec.Covers
noncomputable abbrev relativeEntropyTerm := ApEntropyDefsSpec.relativeEntropyTerm
noncomputable abbrev relativeEntropy := @ApEntropyDefsSpec.relativeEntropy
noncomputable abbrev totalVariation := @ApEntropyDefsSpec.totalVariation

variable {α Ω : Type*}

theorem IsProbabilityVector.le_one {p : α → ℝ} (hp : IsProbabilityVector p) (a : α) :
    p a ≤ 1 := by
  have h := ENNReal.le_tsum (f := fun i => ENNReal.ofReal (p i)) a
  rw [hp.2, ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h

theorem IsProbabilityVector.summable {p : α → ℝ} (hp : IsProbabilityVector p) :
    Summable p := by
  have hne : (∑' a, ENNReal.ofReal (p a)) ≠ ⊤ := hp.2.trans_ne ENNReal.one_ne_top
  simpa only [ENNReal.toReal_ofReal (hp.1 _)] using ENNReal.summable_toReal hne

theorem IsProbabilityVector.tsum_eq_one {p : α → ℝ} (hp : IsProbabilityVector p) :
    (∑' a, p a) = 1 := by
  have h := ENNReal.ofReal_tsum_of_nonneg hp.1 hp.summable
  rw [hp.2, ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hp.1) zero_le_one).mp h

theorem summable_abs_sub_of_probabilityVectors {p q : α → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) : Summable (fun a => |p a - q a|) :=
  (hp.summable.sub hq.summable).abs

section ConditionalLaw

variable [m : MeasurableSpace Ω]

private noncomputable def letterIndicator (A : Ω → α) (a : α) : Ω → ℝ≥0∞ := by
  classical
  exact (A ⁻¹' {a}).indicator 1

private theorem measurable_letterIndicator [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Ω → α} (hA : Measurable A) (a : α) : Measurable (letterIndicator A a) :=
  measurable_const.indicator (hA (measurableSet_singleton a))

theorem letterLaw_isProbabilityVector [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → α} (hA : Measurable A) :
    IsProbabilityVector (letterLaw μ A) := by
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_⟩
  simp only [letterLaw, ApEntropyDefsSpec.letterLaw,
    ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hd : Pairwise (fun a b : α => Disjoint (A ⁻¹' {a}) (A ⁻¹' {b})) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro ω ha hb
    exact hab ((Set.mem_singleton_iff.mp ha).symm.trans (Set.mem_singleton_iff.mp hb))
  rw [← measure_iUnion hd (fun a => hA (measurableSet_singleton a))]
  have hu : (⋃ a : α, A ⁻¹' {a}) = Set.univ := by
    ext ω
    simp
  rw [hu, measure_univ]

theorem conditionalLaw_measurable (μ : Measure Ω) (G : MeasurableSpace Ω)
    (A : Ω → α) (a : α) : Measurable[G] (fun ω => @conditionalLaw α Ω m μ G A ω a) :=
  (measurable_condLExp G μ (letterIndicator A a)).ennreal_toReal

private theorem condLetterIndicator_le_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} (hG : G ≤ m) (A : Ω → α) (a : α) :
    ∀ᵐ ω ∂μ, μ⁻[letterIndicator A a|G] ω ≤ 1 := by
  classical
  have h : letterIndicator A a ≤ᵐ[μ] (1 : Ω → ℝ≥0∞) :=
    Filter.Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ A ⁻¹' {a} <;> simp [letterIndicator, hω]
  have hc := condLExp_mono (mΩ := G) h
  rw [condLExp_one hG μ] at hc
  exact hc

theorem conditionalLaw_ae_isProbabilityVector [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {A : Ω → α} (hG : G ≤ m) (hA : Measurable[m] A) :
    ∀ᵐ ω ∂μ, IsProbabilityVector (@conditionalLaw α Ω m μ G A ω) := by
  classical
  have hs : (∑' a, letterIndicator A a) = (1 : Ω → ℝ≥0∞) := by
    ext ω
    rw [ENNReal.tsum_apply, tsum_eq_single (A ω)]
    · simp [letterIndicator]
    · intro a ha
      have hω : ω ∉ A ⁻¹' {a} := by simpa [eq_comm] using ha
      simp [letterIndicator, hω]
  have hc := condLExp_tsum G (P := μ) (X := letterIndicator A)
    (fun a => Measurable.aemeasurable (μ := μ) (@measurable_letterIndicator α Ω m _ _ A hA a))
  rw [hs, condLExp_one hG μ] at hc
  filter_upwards [hc] with ω hω
  have hsum : (∑' a, μ⁻[letterIndicator A a|G] ω) = 1 := by
    simpa only [ENNReal.tsum_apply, Pi.one_apply] using hω.symm
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_⟩
  change (∑' a, ENNReal.ofReal (μ⁻[letterIndicator A a|G] ω).toReal) = 1
  rw [← hsum]
  apply tsum_congr
  intro a
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    (hsum ▸ ENNReal.le_tsum (f := fun b => μ⁻[letterIndicator A b|G] ω) a))

theorem conditionalLaw_setLIntegral [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω} {A : Ω → α}
    (hG : G ≤ m) (hA : Measurable[m] A) (a : α) {s : Set Ω} (hs : MeasurableSet[G] s) :
    (∫⁻ ω in s, ENNReal.ofReal (@conditionalLaw α Ω m μ G A ω a) ∂μ) =
      μ (s ∩ A ⁻¹' {a}) := by
  let _ : MeasurableSpace Ω := m
  calc
    _ = ∫⁻ ω in s, μ⁻[letterIndicator A a|G] ω ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (condLetterIndicator_le_one μ hG A a)] with ω hω
      exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hω)
    _ = ∫⁻ ω in s, letterIndicator A a ω ∂μ := setLIntegral_condLExp hG μ _ hs
    _ = _ := by
      have he : MeasurableSet[m] (A ⁻¹' {a}) := hA (measurableSet_singleton a)
      calc
        _ = (μ.restrict s) (A ⁻¹' {a}) := lintegral_indicator_one (μ := μ.restrict s) he
        _ = _ := by rw [Measure.restrict_apply he, Set.inter_comm]

end ConditionalLaw

theorem entropyReal_eq_finite {α : Type} [Fintype α] {p : α → ℝ}
    (hp : IsProbabilityVector p) : entropyReal p = LocalUniformity.InfoSpec.entropy p := by
  unfold entropyReal ApEntropyDefsSpec.entropyReal ApEntropyDefsSpec.entropy
    LocalUniformity.InfoSpec.entropy
  rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by
    rw [ENNReal.toReal_ofReal (Real.negMulLog_nonneg (hp.1 a) (hp.le_one a)),
      Real.negMulLog_eq_neg]

theorem relativeEntropy_eq_finite {α : Type} [Fintype α] (p q : α → ℝ) :
    relativeEntropy p q = LocalUniformity.InfoSpec.relativeEntropy p q := by
  classical
  unfold relativeEntropy ApEntropyDefsSpec.relativeEntropy LocalUniformity.InfoSpec.relativeEntropy
  change (if Covers p q then _ else _) = (if Covers p q then _ else _)
  split_ifs
  · let t := fun a => relativeEntropyTerm (p a) (q a)
    change (∑' a, ENNReal.ofReal (t a)) - (∑' a, ENNReal.ofReal (-t a)) =
      ENNReal.ofReal (∑ a, t a)
    have ofReal_max_zero (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by simp
    simp only [tsum_fintype]
    conv_lhs =>
      congr
      · arg 2; ext a; rw [← ofReal_max_zero (t a)]
      · arg 2; ext a; rw [← ofReal_max_zero (-t a)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _),
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _),
      ← ENNReal.ofReal_sub _ (Finset.sum_nonneg (fun _ _ => le_max_right _ _)),
      ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by
      by_cases h : 0 ≤ t a
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · have h' : t a ≤ 0 := le_of_not_ge h
        rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h'), zero_sub, neg_neg]
  · rfl

theorem conditionalEntropy_ne_top_of_finite [Fintype α] [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : MeasurableSpace Ω) (A : Ω → α) :
    @conditionalEntropy α Ω m μ G A ≠ ⊤ := by
  let _ : MeasurableSpace Ω := m
  have hbound (ω : Ω) : entropy (@conditionalLaw α Ω m μ G A ω) ≤
      ∑ _ : α, (1 : ℝ≥0∞) := by
    unfold entropy ApEntropyDefsSpec.entropy
    rw [tsum_fintype]
    apply Finset.sum_le_sum
    intro a _
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact (Real.negMulLog_le_one_sub_self ENNReal.toReal_nonneg).trans
      (sub_le_self _ ENNReal.toReal_nonneg)
  unfold conditionalEntropy ApEntropyDefsSpec.conditionalEntropy
  exact ne_top_of_le_ne_top (lintegral_const_lt_top
    (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.one_ne_top)).ne (lintegral_mono hbound)

/-- Whenever the conditional entropy is finite, its real value is the ordinary
expectation of the real entropies of the conditional vectors. -/
theorem conditionalEntropyReal_eq_integral [Countable α] [m : MeasurableSpace Ω]
    (μ : Measure Ω) {G : MeasurableSpace Ω} (hG : G ≤ m) (A : Ω → α)
    (hfin : @conditionalEntropy α Ω m μ G A ≠ ⊤) :
    @conditionalEntropyReal α Ω m μ G A =
      ∫ ω, entropyReal (@conditionalLaw α Ω m μ G A ω) ∂μ := by
  let _ : MeasurableSpace Ω := m
  have hm : Measurable[m] (fun ω => entropy (@conditionalLaw α Ω m μ G A ω)) := by
    change Measurable[m] (fun ω => ∑' a, ENNReal.ofReal
      (Real.negMulLog (@conditionalLaw α Ω m μ G A ω a)))
    apply Measurable.tsum
    intro a
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_negMulLog.measurable.comp
        ((conditionalLaw_measurable μ G A a).mono hG le_rfl))
  exact (integral_toReal hm.aemeasurable (ae_lt_top' hm.aemeasurable hfin)).symm

end OrdinaryV89
