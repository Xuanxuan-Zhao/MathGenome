import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApEntropy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropyDefs
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

open MeasureTheory
open scoped ENNReal BigOperators

namespace OrdinaryV89.ApEntropy

variable {α β Ω : Type*}

theorem entropySupportBound : Specs.EntropySupportBound := by
  intro α p hp hs
  classical
  let s := hs.toFinset
  have hout : ∀ a ∉ s, p a = 0 := by
    intro a ha
    simpa [s, Function.mem_support] using ha
  have hsum : ∑ a ∈ s, p a = 1 := by
    exact (tsum_eq_sum (f := p) (s := s) hout).symm.trans (IsProbabilityVector.tsum_eq_one hp)
  have hpos : 0 < (s.card : ℝ) := by
    have hn : s.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    exact_mod_cast hn.card_pos
  have h : ∑ a ∈ s, Real.negMulLog (p a) ≤ Real.log (s.card : ℝ) := by
    have ht (a : α) :
        Real.negMulLog (p a) ≤ (s.card : ℝ)⁻¹ - p a + p a * Real.log (s.card : ℝ) := by
      have he := Real.negMulLog_le_one_sub_self (mul_nonneg hpos.le (hp.1 a))
      rw [Real.negMulLog_mul, show Real.negMulLog (s.card : ℝ) =
        -(s.card : ℝ) * Real.log (s.card : ℝ) from rfl] at he
      have hi : (s.card : ℝ) * (s.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
      apply (mul_le_mul_iff_right₀ hpos).1
      nlinarith only [he, hi]
    calc
      _ ≤ ∑ a ∈ s, ((s.card : ℝ)⁻¹ - p a + p a * Real.log (s.card : ℝ)) :=
        Finset.sum_le_sum fun a _ => ht a
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
          Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
        ring
  change (∑' a, ENNReal.ofReal (Real.negMulLog (p a))) ≤ _
  rw [tsum_eq_sum (s := s) (fun a ha => by simp [hout a ha]),
    ← ENNReal.ofReal_sum_of_nonneg (fun a _ => Real.negMulLog_nonneg (hp.1 a) (IsProbabilityVector.le_one hp a)),
    Set.ncard_eq_toFinset_card _ hs]
  exact ENNReal.ofReal_le_ofReal h

theorem letterRangeBound : Specs.LetterRangeBound := by
  intro α Ω _ _ _ μ _ A hA hr
  have hsub : Function.support (letterLaw μ A) ⊆ Set.range A := by
    intro a ha
    by_contra hh
    apply ha
    have he : A ⁻¹' ({a} : Set α) = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h => hh ⟨ω, h⟩
    simp [letterLaw, ApEntropyDefsSpec.letterLaw, he]
  have hp : IsProbabilityVector (letterLaw μ A) := by
    let _ : Countable (Set.range A) := hr.countable.to_subtype
    have hm : Measurable (Set.rangeFactorization A) := hA.subtype_mk
    have he (a : Set.range A) :
        letterLaw μ (Set.rangeFactorization A) a = letterLaw μ A a := by
      have hs : (Set.rangeFactorization A) ⁻¹' {a} = A ⁻¹' {(a : α)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact Subtype.ext_iff
      simp only [letterLaw, ApEntropyDefsSpec.letterLaw, hs]
    have ht := (letterLaw_isProbabilityVector μ hm).2
    simp_rw [he] at ht
    rw [tsum_subtype (Set.range A) (fun a => ENNReal.ofReal (letterLaw μ A a))] at ht
    refine ⟨fun _ => ENNReal.toReal_nonneg, ?_⟩
    rw [← ht]
    apply tsum_congr
    intro a
    by_cases ha : a ∈ Set.range A
    · rw [Set.indicator_of_mem ha]
    · have hz : letterLaw μ A a = 0 := by
        by_contra hn
        exact ha (hsub hn)
      simp [ha, hz]
  let := nonempty_of_isProbabilityMeasure μ
  have hrpos : 0 < (Set.range A).ncard := by
    exact Set.ncard_pos hr |>.mpr (Set.range_nonempty A)
  have hlog : 0 ≤ Real.log ((Set.range A).ncard : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hrpos)
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  change (entropy (letterLaw μ A)).toReal ≤ _
  have hh : entropy (letterLaw μ A) ≤ ENNReal.ofReal (Real.log ((Set.range A).ncard : ℝ)) :=
    (entropySupportBound hp (hr.subset hsub)).trans
    (ENNReal.ofReal_le_ofReal (Real.log_le_log
      (by
        have he : (Function.support (letterLaw μ A)).Nonempty := by
          by_contra hn
          have hz : ∀ a, letterLaw μ A a = 0 := fun a => by
            by_contra hc
            exact hn ⟨a, hc⟩
          have hu := hp.tsum_eq_one
          simp [hz] at hu
        exact_mod_cast (Set.ncard_pos (hr.subset hsub)).2 he)
      (by exact_mod_cast Set.ncard_le_ncard hsub hr)))
  exact ENNReal.toReal_le_of_le_ofReal hlog hh

theorem conditionalSupportBound : Specs.ConditionalSupportBound := by
  intro α Ω _ m _ _ μ _ G A hG hA
  apply lintegral_mono_ae
  filter_upwards [conditionalLaw_ae_isProbabilityVector (m := m) μ hG hA] with ω hp
  exact entropySupportBound hp (Set.toFinite _)

theorem entropyZeroIff : Specs.EntropyZeroIff := by
  intro α p hp
  classical
  change (∑' a, ENNReal.ofReal (Real.negMulLog (p a))) = 0 ↔ _
  rw [ENNReal.tsum_eq_zero]
  constructor
  · intro hz
    have h01 (a : α) : p a = 0 ∨ p a = 1 := by
      by_cases h : p a = 0
      · exact Or.inl h
      right
      by_contra hn
      have hneg := Real.mul_log_neg (lt_of_le_of_ne (hp.1 a) (Ne.symm h))
        (lt_of_le_of_ne (IsProbabilityVector.le_one hp a) hn)
      have hzero := ENNReal.ofReal_eq_zero.mp (hz a)
      rw [Real.negMulLog_eq_neg] at hzero
      linarith
    obtain ⟨a, ha⟩ : ∃ a, p a = 1 := by
      by_contra hn
      have he (a : α) : p a = 0 := (h01 a).resolve_right (fun h => hn ⟨a, h⟩)
      have ht := IsProbabilityVector.tsum_eq_one hp
      simp [he] at ht
    refine ⟨a, ha, fun b hb => (h01 b).resolve_right fun h => ?_⟩
    have ht := ENNReal.sum_le_tsum ({a, b} : Finset α)
      (f := fun c => ENNReal.ofReal (p c))
    rw [hp.2, Finset.sum_insert (by simpa [eq_comm] using hb), Finset.sum_singleton,
      ha, h, ENNReal.ofReal_one] at ht
    norm_num at ht
  · rintro ⟨a, ha, hb⟩ b
    by_cases h : b = a
    · simp [h, ha]
    · simp [hb b h]

theorem continuousOnSimplex : Specs.ContinuousOnSimplex := by
  intro α _
  have h : Continuous (fun p : α → ℝ => ∑ a, Real.negMulLog (p a)) :=
    continuous_finsetSum _ fun a _ => Real.continuous_negMulLog.comp (continuous_apply a)
  apply h.continuousOn.congr
  intro p hp
  change IsProbabilityVector p at hp
  change (∑' a, ENNReal.ofReal (Real.negMulLog (p a))).toReal = _
  rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun a _ =>
    ENNReal.toReal_ofReal (Real.negMulLog_nonneg (hp.1 a) (IsProbabilityVector.le_one hp a))

section Conditional

variable [m : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F G : MeasurableSpace Ω}
  {A : Ω → α} {B : Ω → β}

local notation "law[" m "," μ "]" => @conditionalLaw _ _ m μ
local notation "H[" m "," μ "]" => @conditionalEntropy _ _ m μ

private noncomputable def atom (A : Ω → α) (a : α) : Ω → ℝ :=
  (A ⁻¹' {a}).indicator 1

private theorem atom_measurable (hA : Measurable[m] A) (a : α) :
    Measurable[m] (atom A a) :=
  measurable_const.indicator (hA (measurableSet_singleton a))

private theorem integrable_of_unit_bound {f : Ω → ℝ} (hf : Measurable[m] f)
    (h : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc (0 : ℝ) 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (h.mono fun ω hw => by simpa [Real.norm_eq_abs, abs_of_nonneg hw.1] using hw.2)

private theorem atom_integrable (hA : Measurable[m] A) (a : α) :
    Integrable (atom A a) μ :=
  integrable_of_unit_bound (atom_measurable hA a) (Filter.Eventually.of_forall fun ω => by
    classical
    by_cases h : ω ∈ A ⁻¹' {a} <;> simp [atom, h])

private theorem law_eq_condExp (hA : Measurable[m] A) (a : α) :
    (fun ω => law[m, μ] G A ω a) =ᵐ[μ] μ[atom A a | G] := by
  classical
  let f : Ω → ℝ≥0∞ := (A ⁻¹' {a}).indicator 1
  have hs := hA (measurableSet_singleton a)
  have hfn : (∫⁻ ω, f ω ∂μ) ≠ ⊤ := by
    rw [show f = (A ⁻¹' {a}).indicator (1 : Ω → ℝ≥0∞) from rfl,
      lintegral_indicator_one hs]
    exact measure_ne_top μ _
  have h := toReal_condLExp G (μ := μ) (f := f)
    (measurable_const.indicator hs).aemeasurable hfn
  have he : (fun x => (f x).toReal) = atom A a := by
    ext ω
    by_cases hw : ω ∈ A ⁻¹' {a} <;> simp [f, atom, hw]
  rw [he] at h
  exact h

omit [MeasurableSpace α] [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
private theorem measurable_entropyLaw [Countable α] :
    Measurable[G] (fun ω => entropy (law[m, μ] G A ω)) := by
  apply Measurable.tsum
  intro a
  exact ENNReal.measurable_ofReal.comp
    (Real.continuous_negMulLog.measurable.comp (conditionalLaw_measurable (m := m) μ G A a))

private theorem law_mem_unit [Countable α] (hG : G ≤ m) (hA : Measurable[m] A)
    (a : α) : ∀ᵐ ω ∂μ, law[m, μ] G A ω a ∈ Set.Icc (0 : ℝ) 1 :=
  (conditionalLaw_ae_isProbabilityVector (m := m) μ hG hA).mono fun _ h =>
    ⟨h.1 a, IsProbabilityVector.le_one h a⟩

theorem conditioningDecreases : Specs.ConditioningDecreases := by
  intro α Ω _ m _ _ μ _ F G A hFG hG hA
  let _ : MeasurableSpace Ω := m
  have hF : F ≤ m := hFG.trans hG
  change (∫⁻ ω, ∑' a, ENNReal.ofReal (Real.negMulLog (law[m, μ] G A ω a)) ∂μ) ≤
    ∫⁻ ω, ∑' a, ENNReal.ofReal (Real.negMulLog (law[m, μ] F A ω a)) ∂μ
  have hm (K : MeasurableSpace Ω) (hK : K ≤ m) (a : α) :
      Measurable[m] (fun ω => Real.negMulLog (law[m, μ] K A ω a)) :=
    Real.continuous_negMulLog.measurable.comp
      ((conditionalLaw_measurable (m := m) μ K A a).mono hK le_rfl)
  rw [lintegral_tsum (fun a => (hm G hG a).ennreal_ofReal.aemeasurable),
    lintegral_tsum (fun a => (hm F hF a).ennreal_ofReal.aemeasurable)]
  apply ENNReal.tsum_le_tsum
  intro a
  let X := fun ω => law[m, μ] G A ω a
  let Y := fun ω => Real.negMulLog (X ω)
  have hX : Integrable X μ :=
    integrable_of_unit_bound ((conditionalLaw_measurable (m := m) μ G A a).mono hG le_rfl)
      (law_mem_unit hG hA a)
  have hY0 : 0 ≤ᵐ[μ] Y := (law_mem_unit hG hA a).mono fun _ h =>
    Real.negMulLog_nonneg h.1 h.2
  have hY : Integrable Y μ := integrable_of_unit_bound (hm G hG a)
    ((law_mem_unit hG hA a).mono fun _ h =>
      ⟨Real.negMulLog_nonneg h.1 h.2,
        (Real.negMulLog_le_one_sub_self h.1).trans (sub_le_self _ h.1)⟩)
  have ht : μ[X | F] =ᵐ[μ] (fun ω => law[m, μ] F A ω a) :=
    (condExp_congr_ae (law_eq_condExp (G := G) hA a)).trans
      ((condExp_condExp_of_le hFG hG).trans (law_eq_condExp (G := F) hA a).symm)
  have hj := (ConcaveOn.condExp_map_le (μ := μ) hF Real.concaveOn_negMulLog
    (Real.continuous_negMulLog.upperSemicontinuous.upperSemicontinuousOn _)
    ((law_mem_unit hG hA a).mono fun _ h => h.1) isClosed_Ici hX hY)
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (μ[Y | F] ω) ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hY hY0,
        ← ofReal_integral_eq_lintegral_ofReal integrable_condExp (condExp_nonneg hY0),
        integral_condExp hF]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hj, ht] with ω h hw
      exact ENNReal.ofReal_le_ofReal (hw ▸ h)


/-- The conditional mass of a fiber is its density when testing with the coarser field. -/
private theorem integral_on_fiber [Countable α] (hG : G ≤ m) (hA : Measurable[m] A)
    (a : α) {f : Ω → ℝ≥0∞} (hf : Measurable[G] f) :
    (∫⁻ ω in A ⁻¹' {a}, f ω ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (law[m, μ] G A ω a) * f ω ∂μ := by
  let p : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (law[m, μ] G A ω a)
  have hp : Measurable[G] p := (conditionalLaw_measurable (m := m) μ G A a).ennreal_ofReal
  have he : (μ.restrict (A ⁻¹' {a})).trim hG = (μ.trim hG).withDensity p := by
    apply Measure.ext
    intro s hs
    rw [trim_measurableSet_eq hG hs, Measure.restrict_apply (hG _ hs),
      withDensity_apply p hs, setLIntegral_trim hG hp hs]
    exact (conditionalLaw_setLIntegral (m := m) μ hG hA a hs).symm
  rw [← lintegral_trim hG hf, he, lintegral_withDensity_eq_lintegral_mul _ hp hf,
    lintegral_trim hG (hp.mul hf)]
  rfl

omit [IsProbabilityMeasure μ] in
private theorem fiber_partition [Countable α] (hA : Measurable[m] A)
    (f : Ω → ℝ≥0∞) (s : Set Ω) (hs : MeasurableSet[m] s) :
    (∫⁻ ω in s, f ω ∂μ) = ∑' a, ∫⁻ ω in s ∩ A ⁻¹' {a}, f ω ∂μ := by
  have hu : (⋃ a : α, s ∩ A ⁻¹' {a}) = s := by
    ext ω
    simp
  have hd : Pairwise (Function.onFun Disjoint (fun a : α => s ∩ A ⁻¹' {a})) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro ω ha hb
    exact hab ((Set.mem_singleton_iff.mp ha.2).symm.trans (Set.mem_singleton_iff.mp hb.2))
  rw [← lintegral_iUnion (fun a => hs.inter (hA (measurableSet_singleton a))) hd, hu]

private theorem law_at_letter_pos [Countable α] (hG : G ≤ m) (hA : Measurable[m] A) :
    ∀ᵐ ω ∂μ, 0 < law[m, μ] G A ω (A ω) := by
  classical
  have hz (a : α) : ∀ᵐ ω ∂μ, A ω = a → 0 < law[m, μ] G A ω a := by
    let s := {ω | law[m, μ] G A ω a = 0}
    have hs : MeasurableSet[G] s :=
      (conditionalLaw_measurable (m := m) μ G A a) (measurableSet_singleton 0)
    have hint : (∫⁻ ω in s, ENNReal.ofReal (law[m, μ] G A ω a) ∂μ) = 0 := by
      rw [← lintegral_zero]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hG _ hs)] with ω hω
      change law[m, μ] G A ω a = 0 at hω
      simp [hω]
    rw [conditionalLaw_setLIntegral (m := m) μ hG hA a hs] at hint
    rw [ae_iff]
    apply Eq.trans _ hint
    congr 1
    ext ω
    have hn : 0 ≤ law[m, μ] G A ω a := ENNReal.toReal_nonneg
    simp only [s, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      not_imp, not_lt]
    exact ⟨fun h => ⟨le_antisymm h.2 hn, h.1⟩, fun h => ⟨h.2, h.1.le⟩⟩
  filter_upwards [ae_all_iff.mpr hz] with ω hω
  exact hω (A ω) rfl

/-- Evaluate the conditional mass at the observed letter before taking the logarithm. -/
private theorem entropy_eq_expected_surprisal [Countable α] (hG : G ≤ m)
    (hA : Measurable[m] A) :
    H[m, μ] G A = ∫⁻ ω, ENNReal.ofReal (-Real.log (law[m, μ] G A ω (A ω))) ∂μ := by
  let f (a : α) (ω : Ω) := ENNReal.ofReal (-Real.log (law[m, μ] G A ω a))
  have hf (a : α) : Measurable[G] (f a) :=
    (Real.measurable_log.comp (conditionalLaw_measurable (m := m) μ G A a)).neg.ennreal_ofReal
  have he (ω : Ω) (a : α) :
      ENNReal.ofReal (Real.negMulLog (law[m, μ] G A ω a)) =
        ENNReal.ofReal (law[m, μ] G A ω a) * f a ω := by
    rw [← ENNReal.ofReal_mul (show 0 ≤ law[m, μ] G A ω a from ENNReal.toReal_nonneg)]
    congr 1
    rw [Real.negMulLog_eq_neg, mul_neg]
  change (∫⁻ ω, ∑' a, ENNReal.ofReal (Real.negMulLog (law[m, μ] G A ω a)) ∂μ) = _
  simp_rw [he]
  have hm (a : α) : AEMeasurable[m] (fun ω => ENNReal.ofReal (law[m, μ] G A ω a) * f a ω) μ :=
    (((conditionalLaw_measurable (m := m) μ G A a).ennreal_ofReal.mul
      (hf a)).mono hG le_rfl).aemeasurable
  rw [lintegral_tsum hm]
  have hpart := fiber_partition (m := m) (μ := μ) hA (fun ω => f (A ω) ω) Set.univ MeasurableSet.univ
  rw [Measure.restrict_univ] at hpart
  rw [hpart]
  simp only [Set.univ_inter]
  apply tsum_congr
  intro a
  rw [← integral_on_fiber (m := m) hG hA a (hf a)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hA (measurableSet_singleton a))] with ω hω
  change A ω = a at hω
  rw [hω]

omit m [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem measurable_fiber_section {mα : MeasurableSpace α} {A : Ω → α}
    {s : Set Ω} (hs : MeasurableSet[G ⊔ mα.comap A] s) (a : α) :
    ∃ t, MeasurableSet[G] t ∧ s ∩ A ⁻¹' {a} = t ∩ A ⁻¹' {a} := by
  let j : (A ⁻¹' {a}) → Ω := Subtype.val
  have hj : A ∘ j = fun _ => a := funext fun x => x.property
  have he : (G ⊔ mα.comap A).comap j = G.comap j := by
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, hj,
      MeasurableSpace.comap_const, sup_bot_eq]
  have hs' : MeasurableSet[G.comap j] (j ⁻¹' s) := he ▸
    (MeasurableSpace.measurableSet_comap.mpr ⟨s, hs, rfl⟩ :
      MeasurableSet[(G ⊔ mα.comap A).comap j] (j ⁻¹' s))
  obtain ⟨t, ht, ht'⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  refine ⟨t, ht, ?_⟩
  ext ω
  constructor
  · rintro ⟨hω, ha⟩
    exact ⟨show (⟨ω, ha⟩ : A ⁻¹' {a}) ∈ j ⁻¹' t from ht'.symm ▸ hω, ha⟩
  · rintro ⟨hω, ha⟩
    exact ⟨show (⟨ω, ha⟩ : A ⁻¹' {a}) ∈ j ⁻¹' s from ht' ▸ hω, ha⟩

private theorem law_ae_eq_of_setLIntegral
    {γ : Type*} [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {C : Ω → γ} (hG : G ≤ m) (hC : Measurable[m] C) (c : γ)
    {f : Ω → ℝ≥0∞} (hf : Measurable[G] f)
    (h : ∀ s, MeasurableSet[G] s → (∫⁻ ω in s, f ω ∂μ) = μ (s ∩ C ⁻¹' {c})) :
    f =ᵐ[μ] fun ω => ENNReal.ofReal (law[m, μ] G C ω c) := by
  classical
  let X : Ω → ℝ≥0∞ := (C ⁻¹' {c}).indicator 1
  have he (s) (hs : MeasurableSet[G] s) :
      (∫⁻ ω in s, X ω ∂μ) = μ (s ∩ C ⁻¹' {c}) := by
    rw [lintegral_indicator_one (hC (measurableSet_singleton c)),
      Measure.restrict_apply (hC (measurableSet_singleton c)), Set.inter_comm]
  refine (ae_eq_condLExp hG μ X hf (fun s hs => (h s hs).trans (he s hs).symm)).trans ?_
  apply (ae_eq_condLExp hG μ X (conditionalLaw_measurable (m := m) μ G C c).ennreal_ofReal
    (fun s hs => (conditionalLaw_setLIntegral (m := m) μ hG hC c hs).trans (he s hs).symm)).symm

private theorem law_pair_le_left (hA : Measurable[m] A) (hB : Measurable[m] B)
    (a : α) (b : β) :
    ∀ᵐ ω ∂μ, law[m, μ] G (fun x => (A x, B x)) ω (a, b) ≤ law[m, μ] G A ω a := by
  let _ : MeasurableSpace Ω := m
  have h := condExp_mono (μ := μ) (m := G) (atom_integrable (μ := μ) (hA.prodMk hB) (a, b))
    (atom_integrable (μ := μ) hA a) (Filter.Eventually.of_forall fun ω => by
      classical
      by_cases hw : A ω = a <;> by_cases hv : B ω = b <;>
        simp [atom, hw, hv])
  filter_upwards [h, law_eq_condExp (μ := μ) (G := G) (hA.prodMk hB) (a, b),
    law_eq_condExp (μ := μ) (G := G) hA a] with ω hω hJ hL
  exact hJ.trans_le (hω.trans_eq hL.symm)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Factor the joint conditional mass on the observed fiber of the first letter. -/
private theorem conditional_pair_factor [Countable α] {mα : MeasurableSpace α}
    [@MeasurableSingletonClass α mα] {A : Ω → α} (hG : G ≤ m)
    (hA : @Measurable Ω α m mα A) (hB : Measurable[m] B) (b : β) :
    ∀ᵐ ω ∂μ, law[m, μ] G (fun x => (A x, B x)) ω (A ω, b) =
      law[m, μ] G A ω (A ω) * law[m, μ] (G ⊔ mα.comap A) B ω b := by
  classical
  let _ : MeasurableSpace Ω := m
  let _ : MeasurableSpace α := mα
  let K := G ⊔ mα.comap A
  have hK : K ≤ m := sup_le hG hA.comap_le
  have hAK : Measurable[K] A := Measurable.of_comap_le le_sup_right
  let J := fun x => (A x, B x)
  let r (a : α) (ω : Ω) := law[m, μ] G J ω (a, b) / law[m, μ] G A ω a
  have hr (a : α) : Measurable[G] (r a) :=
    (conditionalLaw_measurable (m := m) μ G J (a, b)).div
      (conditionalLaw_measurable (m := m) μ G A a)
  have hr0 (a : α) (ω : Ω) : 0 ≤ r a ω :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hf : Measurable[K] (fun ω => ENNReal.ofReal (r (A ω) ω)) := by
    intro s hs
    have he : (fun ω => ENNReal.ofReal (r (A ω) ω)) ⁻¹' s =
        ⋃ a : α, A ⁻¹' {a} ∩ (fun ω => ENNReal.ofReal (r a ω)) ⁻¹' s := by
      ext ω
      simp
    rw [he]
    exact MeasurableSet.iUnion fun a =>
      (hAK (measurableSet_singleton a)).inter ((hr a).ennreal_ofReal.mono le_sup_left le_rfl hs)
  have hmul (a : α) : ∀ᵐ ω ∂μ, law[m, μ] G A ω a * r a ω = law[m, μ] G J ω (a, b) := by
    filter_upwards [law_pair_le_left (m := m) (μ := μ) (G := G) hA hB a b] with ω hω
    by_cases hp : law[m, μ] G A ω a = 0
    · have hz : law[m, μ] G J ω (a, b) = 0 :=
        le_antisymm (hω.trans_eq hp) ENNReal.toReal_nonneg
      simp [hp, hz]
    · dsimp [r]
      field_simp
  have htest (s : Set Ω) (hs : MeasurableSet[K] s) :
      (∫⁻ ω in s, ENNReal.ofReal (r (A ω) ω) ∂μ) = μ (s ∩ B ⁻¹' {b}) := by
    have hs' : MeasurableSet[m] s := hK _ hs
    calc
      _ = ∑' a, ∫⁻ ω in s ∩ A ⁻¹' {a}, ENNReal.ofReal (r (A ω) ω) ∂μ :=
        fiber_partition (m := m) hA _ _ hs'
      _ = ∑' a, ∫⁻ ω in (s ∩ B ⁻¹' {b}) ∩ A ⁻¹' {a}, (1 : ℝ≥0∞) ∂μ := by
        apply tsum_congr
        intro a
        obtain ⟨t, ht, ht'⟩ := measurable_fiber_section hs a
        have ht'' : (s ∩ B ⁻¹' {b}) ∩ A ⁻¹' {a} = t ∩ J ⁻¹' {(a, b)} := by
          calc
            _ = (s ∩ A ⁻¹' {a}) ∩ B ⁻¹' {b} := by
              rw [Set.inter_right_comm]
            _ = _ := by
              rw [ht']
              ext ω
              simp [J, and_assoc]
        rw [ht', ht'']
        calc
          _ = ∫⁻ ω in t ∩ A ⁻¹' {a}, ENNReal.ofReal (r a ω) ∂μ := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem ((hG _ ht).inter (hA (measurableSet_singleton a)))]
              with ω hω
            have ha : A ω = a := hω.2
            rw [ha]
          _ = ∫⁻ ω in t, ENNReal.ofReal (law[m, μ] G A ω a) *
                ENNReal.ofReal (r a ω) ∂μ := by
            rw [← lintegral_indicator (hG _ ht)]
            have hi := integral_on_fiber (m := m) (μ := μ) hG hA a
              ((hr a).ennreal_ofReal.indicator ht)
            rw [lintegral_indicator (hG _ ht), Measure.restrict_restrict (hG _ ht)] at hi
            refine hi.trans (lintegral_congr fun ω => ?_)
            by_cases hω : ω ∈ t <;> simp [hω]
          _ = ∫⁻ ω in t, ENNReal.ofReal (law[m, μ] G J ω (a, b)) ∂μ := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_of_ae (hmul a)] with ω hω
            rw [← ENNReal.ofReal_mul (show 0 ≤ law[m, μ] G A ω a from ENNReal.toReal_nonneg), hω]
          _ = _ := by
            rw [conditionalLaw_setLIntegral (m := m) μ hG (hA.prodMk hB) (a, b) ht, lintegral_const,
              one_mul, Measure.restrict_apply_univ]
      _ = _ := by
        rw [← fiber_partition (m := m) hA _ _ (hs'.inter (hB (measurableSet_singleton b))),
          lintegral_const, one_mul, Measure.restrict_apply_univ]
  have he := law_ae_eq_of_setLIntegral (m := m) hK hB b hf htest
  filter_upwards [he, ae_all_iff.mpr hmul] with ω hw hω
  have hrw := congrArg ENNReal.toReal hw
  change (ENNReal.ofReal (r (A ω) ω)).toReal =
    (ENNReal.ofReal (law[m, μ] K B ω b)).toReal at hrw
  rw [ENNReal.toReal_ofReal (hr0 _ _), ENNReal.toReal_ofReal (show 0 ≤ law[m, μ] K B ω b from ENNReal.toReal_nonneg)] at hrw
  exact (hω (A ω)).symm.trans (congrArg (law[m, μ] G A ω (A ω) * ·) hrw)


theorem conditionalChainRule : Specs.ConditionalChainRule := by
  intro α β Ω _ _ m mα _ _ _ μ _ G A B hG hA hB
  let _ : MeasurableSpace Ω := m
  let K := G ⊔ mα.comap A
  have hK : K ≤ m := sup_le hG hA.comap_le
  let J := fun ω => (A ω, B ω)
  have hp := ae_all_iff.mpr
    (fun b => conditional_pair_factor (m := m) (μ := μ) hG hA hB b)
  change H[m, μ] G J = H[m, μ] G A + H[m, μ] K B
  rw [entropy_eq_expected_surprisal (m := m) hG (hA.prodMk hB),
    entropy_eq_expected_surprisal (m := m) hG hA,
    entropy_eq_expected_surprisal (m := m) hK hB]
  let f (ω : Ω) := ENNReal.ofReal (-Real.log (law[m, μ] G A ω (A ω)))
  let g (ω : Ω) := ENNReal.ofReal (-Real.log (law[m, μ] K B ω (B ω)))
  have hm : Measurable[m] f := by
    intro s hs
    have he : f ⁻¹' s = ⋃ a : α, A ⁻¹' {a} ∩
        (fun ω => ENNReal.ofReal (-Real.log (law[m, μ] G A ω a))) ⁻¹' s := by
      ext ω
      simp [f]
    rw [he]
    exact MeasurableSet.iUnion fun a => (hA (measurableSet_singleton a)).inter
      (((Real.measurable_log.comp (conditionalLaw_measurable (m := m) μ G A a)).neg.ennreal_ofReal
        |>.mono hG le_rfl) hs)
  change _ = (∫⁻ ω, f ω ∂μ) + ∫⁻ ω, g ω ∂μ
  rw [← lintegral_add_left hm g]
  apply lintegral_congr_ae
  filter_upwards [hp, law_at_letter_pos (m := m) (μ := μ) hG hA,
    law_at_letter_pos (m := m) (μ := μ) hK hB,
    conditionalLaw_ae_isProbabilityVector (m := m) μ hG hA,
    conditionalLaw_ae_isProbabilityVector (m := m) μ hK hB] with ω hw ha hb hpa hpb
  change ENNReal.ofReal (-Real.log (law[m, μ] G J ω (A ω, B ω))) = f ω + g ω
  have hf := neg_nonneg.mpr (Real.log_nonpos ha.le (IsProbabilityVector.le_one hpa (A ω)))
  have hg := neg_nonneg.mpr (Real.log_nonpos hb.le (IsProbabilityVector.le_one hpb (B ω)))
  dsimp only [f, g]
  rw [hw (B ω), Real.log_mul ha.ne' hb.ne', neg_add_rev, add_comm, ENNReal.ofReal_add hf hg]

theorem conditionalSubadditivity : Specs.ConditionalSubadditivity := by
  intro α β Ω _ _ m mα _ _ _ μ _ G A B hG hA hB
  let _ : MeasurableSpace Ω := m
  exact (conditionalChainRule (m := m) μ hG hA hB).le.trans
    (add_le_add_right (conditioningDecreases (m := m) μ le_sup_left
      (sup_le hG hA.comap_le) hB) _)

private theorem entropy_pair_swap [Countable α] [Countable β] (hG : G ≤ m)
    (hA : Measurable[m] A) (hB : Measurable[m] B) :
    H[m, μ] G (fun x => (A x, B x)) = H[m, μ] G (fun x => (B x, A x)) := by
  let _ : MeasurableSpace Ω := m
  rw [entropy_eq_expected_surprisal (m := m) hG (hA.prodMk hB),
    entropy_eq_expected_surprisal (m := m) hG (hB.prodMk hA)]
  apply lintegral_congr
  intro ω
  have he : (fun x => (A x, B x)) ⁻¹' {(A ω, B ω)} =
      (fun x => (B x, A x)) ⁻¹' {(B ω, A ω)} := by
    ext x
    simp [and_comm]
  simp only [conditionalLaw, ApEntropyDefsSpec.conditionalLaw, he]

private theorem entropy_of_measurable [Countable α] (hG : G ≤ m) (hA : Measurable[G] A) :
    H[m, μ] G A = 0 := by
  let _ : MeasurableSpace Ω := m
  rw [entropy_eq_expected_surprisal (m := m) hG (hA.mono hG le_rfl)]
  have he (a : α) : (fun ω => law[m, μ] G A ω a) =ᵐ[μ] atom A a := by
    refine (law_eq_condExp (m := m) (hA.mono hG le_rfl) a).trans ?_
    rw [condExp_of_stronglyMeasurable hG (atom_measurable (m := G) hA a).stronglyMeasurable
      (atom_integrable (m := m) (hA.mono hG le_rfl) a)]
  rw [← lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr he] with ω hω
  rw [hω (A ω)]
  simp [atom]

theorem entropyOfDeterminedLetter : Specs.EntropyOfDeterminedLetter := by
  intro α β Ω _ _ m mα _ _ _ μ _ G A B hG hA hB
  let _ : MeasurableSpace Ω := m
  have hK : G ⊔ mα.comap A ≤ m := sup_le hG hA.comap_le
  have hBm := hB.mono hK le_rfl
  calc
    H[m, μ] G B ≤ H[m, μ] G (fun ω => (B ω, A ω)) := by
      exact le_self_add.trans (conditionalChainRule (m := m) μ hG hBm hA).symm.le
    _ = H[m, μ] G (fun ω => (A ω, B ω)) := (entropy_pair_swap (m := m) hG hA hBm).symm
    _ = H[m, μ] G A := by
      refine (conditionalChainRule (m := m) μ hG hA hBm).trans ?_
      have he := entropy_of_measurable (m := m) (μ := μ) hK hB
      exact (congrArg (H[m, μ] G A + ·) he).trans (add_zero _)

theorem zeroConditionalEntropyRecovery : Specs.ZeroConditionalEntropyRecovery := by
  intro α Ω _ m _ _ μ _ G A hG hA hz
  classical
  let _ : MeasurableSpace Ω := m
  let hn := nonempty_of_isProbabilityMeasure μ
  let a₀ := A (Classical.choice hn)
  let s (a : α) := {ω | law[m, μ] G A ω a = 1 ∧ ∀ b ≠ a, law[m, μ] G A ω b = 0}
  have hs (a : α) : MeasurableSet[G] (s a) := by
    have he : s a = (fun ω => law[m, μ] G A ω a) ⁻¹' {1} ∩
        ⋂ b : {b : α // b ≠ a}, (fun ω => law[m, μ] G A ω b) ⁻¹' {0} := by
      ext ω
      simp [s]
    rw [he]
    exact ((conditionalLaw_measurable (m := m) μ G A a) (measurableSet_singleton 1)).inter
      (MeasurableSet.iInter fun b =>
        (conditionalLaw_measurable (m := m) μ G A b) (measurableSet_singleton 0))
  have huniq {ω a b} (ha : ω ∈ s a) (hb : ω ∈ s b) : a = b := by
    by_contra h
    exact one_ne_zero (hb.1.symm.trans (ha.2 _ (Ne.symm h)))
  let R (ω : Ω) : α := if h : ∃ a, ω ∈ s a then h.choose else a₀
  have hR (a : α) (ω : Ω) (h : ω ∈ s a) : R ω = a := by
    have hex : ∃ a, ω ∈ s a := ⟨a, h⟩
    exact (dite_eq_left hex).trans (huniq hex.choose_spec h)
  have hRm : Measurable[G] R := by
    apply @measurable_to_countable' α Ω _ _ G
    intro a
    have he : R ⁻¹' {a} = s a ∪ ((⋃ b, s b)ᶜ ∩ (fun _ : Ω => a₀) ⁻¹' {a}) := by
      ext ω
      by_cases hex : ∃ b, ω ∈ s b
      · obtain ⟨b, hb⟩ := hex
        have hv : ω ∈ ⋃ b, s b := Set.mem_iUnion.mpr ⟨b, hb⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, hv, not_true_eq_false, false_and, or_false]
        exact ⟨fun he => he ▸ (hR b ω hb ▸ hb), hR a ω⟩
      · have hw : ω ∉ s a := fun h => hex ⟨a, h⟩
        have hnone (i : α) : ω ∉ s i := fun hi => hex ⟨i, hi⟩
        simp [R, hw, hnone]
    rw [he]
    exact (hs a).union ((MeasurableSet.iUnion hs).compl.inter
      (measurable_const (measurableSet_singleton a)))
  have hz' : ∀ᵐ ω ∂μ, entropy (law[m, μ] G A ω) = 0 :=
    (lintegral_eq_zero_iff ((measurable_entropyLaw (m := m) (G := G) (μ := μ) (A := A)).mono
      hG le_rfl)).mp hz
  have hpoint : ∀ᵐ ω ∂μ, ω ∈ s (R ω) := by
    filter_upwards [hz', conditionalLaw_ae_isProbabilityVector (m := m) μ hG hA] with ω hω hp
    obtain ⟨a, ha⟩ := (entropyZeroIff hp).1 hω
    exact hR a ω ha ▸ ha
  have hae (a : α) : ∀ᵐ ω ∂μ, ω ∈ s a → A ω = a := by
    have hmeasure : μ (s a) = μ (s a ∩ A ⁻¹' {a}) := by
      rw [← conditionalLaw_setLIntegral (m := m) μ hG hA a (hs a),
        ← Measure.restrict_apply_univ, ← mul_one (μ.restrict (s a) Set.univ)]
      rw [mul_comm, ← lintegral_const]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hG _ (hs a))] with ω hw
      simp [hw.1]
    rw [ae_iff]
    have ht := measure_inter_add_sdiff (μ := μ) (s a) (hA (measurableSet_singleton a))
    rw [hmeasure] at ht
    have hz := (ENNReal.add_right_inj (measure_ne_top μ _)).mp (ht.trans (add_zero _).symm)
    have he : {ω | ¬(ω ∈ s a → A ω = a)} = s a \ A ⁻¹' {a} := by
      ext ω
      simp
    rw [he]
    exact hz
  refine ⟨R, hRm, ?_, hpoint.mono fun ω hω => hω.1⟩
  filter_upwards [hpoint, ae_all_iff.mpr hae] with ω hω he
  exact (he (R ω) hω).symm

end Conditional
end OrdinaryV89.ApEntropy
