import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Entropy
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.BitRules
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped ENNReal BigOperators
open OrdinaryV89.ApEntropyDefsSpec
open ShiftLimits.BitRulesSpec

namespace ShiftLimits

noncomputable section

private theorem logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem conditionalFinite {Ω α : Type*} [m : MeasurableSpace Ω] [Finite α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : MeasurableSpace Ω) (A : Ω → α) :
    conditionalEntropy (m := m) μ G A ≠ ⊤ := by
  let := Fintype.ofFinite α
  exact OrdinaryV89.conditionalEntropy_ne_top_of_finite (m := m) μ G A

theorem entropySupportBound : entropySupportBoundStatement := by
  intro α _ p hp
  apply div_le_div_of_nonneg_right _ logTwoPos.le
  apply ENNReal.toReal_le_of_le_ofReal
  · by_cases h : (Function.support p).ncard = 0
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  · exact OrdinaryV89.ApEntropy.entropySupportBound hp (Set.toFinite _)

theorem letterEntropyRangeBound : letterEntropyRangeBoundStatement := by
  intro Ω α _ _ _ _ μ _ A hA
  obtain ⟨hn, hb⟩ := OrdinaryV89.ApEntropy.letterRangeBound μ hA (Set.toFinite _)
  exact ⟨div_nonneg hn logTwoPos.le, div_le_div_of_nonneg_right hb logTwoPos.le⟩

theorem conditionalEntropyChainRule : conditionalEntropyChainRuleStatement := by
  intro Ω α β m ma _ _ _ _ _ μ _ G A B hG hA hB
  let _ : MeasurableSpace Ω := m
  unfold EntropySpec.conditionalEntropyBits conditionalEntropyReal
  rw [OrdinaryV89.ApEntropy.conditionalChainRule (m := m) μ hG hA hB,
    ENNReal.toReal_add (conditionalFinite (m := m) μ G A) (conditionalFinite (m := m) μ _ B), add_div]

theorem conditionalEntropyDecreases : conditionalEntropyDecreasesStatement := by
  intro Ω α m _ _ _ μ _ F G A hFG hG hA
  let _ : MeasurableSpace Ω := m
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (conditionalFinite (m := m) μ F A)
      (OrdinaryV89.ApEntropy.conditioningDecreases (m := m) μ hFG hG hA)) logTwoPos.le

theorem conditionalEntropySubadditive : conditionalEntropySubadditiveStatement := by
  intro Ω α β m _ _ _ _ _ _ μ _ G A B hG hA hB
  let _ : MeasurableSpace Ω := m
  unfold EntropySpec.conditionalEntropyBits conditionalEntropyReal
  rw [← add_div, ← ENNReal.toReal_add (conditionalFinite (m := m) μ G A) (conditionalFinite (m := m) μ G B)]
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨conditionalFinite (m := m) μ G A, conditionalFinite (m := m) μ G B⟩)
      (OrdinaryV89.ApEntropy.conditionalSubadditivity (m := m) μ hG hA hB)) logTwoPos.le

theorem conditionalEntropyDetermined : conditionalEntropyDeterminedStatement := by
  intro Ω α β m ma _ _ mb _ _ μ _ G A B hG hA hB
  let _ : MeasurableSpace Ω := m
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (conditionalFinite (m := m) μ G A)
      (OrdinaryV89.ApEntropy.entropyOfDeterminedLetter (m := m) μ hG hA hB)) logTwoPos.le

theorem conditionalEntropyLossless : conditionalEntropyLosslessStatement := by
  intro Ω α β m ma _ _ mb _ _ μ _ G A f hG hA hf
  let _ : MeasurableSpace Ω := m
  classical
  have hfM : Measurable f := measurable_of_countable f
  have hFA : Measurable (f ∘ A) := hfM.comp hA
  have : Nonempty α := (nonempty_of_isProbabilityMeasure μ).map A
  let g : β → α := Function.invFunOn f (Set.range A)
  have hback : g ∘ (f ∘ A) = A := funext fun x => hf.leftInvOn_invFunOn ⟨x, rfl⟩
  have hgM : Measurable g := measurable_of_countable g
  apply le_antisymm
  · exact conditionalEntropyDetermined μ hG hA
      ((hfM.comp (Measurable.of_comap_le le_rfl)).mono le_sup_right le_rfl)
  · have hdecode : Measurable[G ⊔ mb.comap (f ∘ A)] (g ∘ (f ∘ A)) :=
      hgM.comp ((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl)
    rw [hback] at hdecode
    exact conditionalEntropyDetermined μ hG hFA hdecode

theorem entropyContinuousOnSimplex : entropyContinuousOnSimplexStatement := by
  intro α _
  exact (OrdinaryV89.ApEntropy.continuousOnSimplex (α := α)).div_const _

private theorem entropyRealSum {α : Type*} [Fintype α] {p : α → ℝ}
    (h₀ : ∀ a, 0 ≤ p a) (h₁ : ∀ a, p a ≤ 1) :
    entropyReal p = ∑ a, Real.negMulLog (p a) := by
  unfold entropyReal entropy
  rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_ofReal (Real.negMulLog_nonneg (h₀ a) (h₁ a))

open private atom law_eq_condExp entropy_of_measurable from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy

theorem conditionalEntropyBlockSubadditive : conditionalEntropyBlockSubadditiveStatement := by
  intro Ω n
  induction n with
  | zero =>
    intro α m mα _ _ μ _ G A hG hA
    let _ : MeasurableSpace Ω := m
    have hm : Measurable[G] (fun x i => A i x) :=
      (@measurable_pi_iff Ω (Fin 0) α G mα _).mpr (fun i => Fin.elim0 i)
    change (conditionalEntropy (m := m) μ G (fun x i => A i x)).toReal / Real.log 2 ≤ _
    have hz : conditionalEntropy (m := m) μ G (fun x i => A i x) = 0 :=
      entropy_of_measurable (m := m) hG hm
    rw [hz]
    simp
  | succ n ih =>
    intro α m mα _ _ μ _ G A hG hA
    let _ : MeasurableSpace Ω := m
    let B (x : Ω) (i : Fin n) := A i.succ x
    let e := MeasurableEquiv.piFinSuccAbove α 0
    have hW : Measurable (fun x i => A i x) := measurable_pi_iff.mpr hA
    have he : e ∘ (fun x i => A i x) = fun x => (A 0 x, B x) := by
      funext x
      rfl
    calc
      _ = conditionalEntropyBits (m := m) μ G (fun x => (A 0 x, B x)) := by
        exact (conditionalEntropyLossless μ hG hW e.injective.injOn).symm
      _ ≤ conditionalEntropyBits (m := m) μ G (A 0) + conditionalEntropyBits (m := m) μ G B :=
        conditionalEntropySubadditive μ hG (hA 0) (measurable_pi_iff.mpr fun i => hA i.succ)
      _ ≤ _ := by
        rw [Fin.sum_univ_succ]
        exact add_le_add_right (ih μ hG (fun i => hA i.succ)) _

theorem conditionalEntropyBot : conditionalEntropyBotStatement := by
  intro Ω α m _ _ _ μ _ A hA
  have he (a : α) :
      (fun x => conditionalLaw (m := m) μ ⊥ A x a) =ᵐ[μ] fun _ => letterLaw μ A a := by
    refine (law_eq_condExp (m := m) (G := ⊥) hA a).trans ?_
    rw [condExp_bot]
    simp [atom, letterLaw, measureReal_def, integral_indicator (hA (measurableSet_singleton a))]
  unfold EntropySpec.conditionalEntropyBits EntropySpec.letterEntropyBits
  unfold conditionalEntropyReal conditionalEntropy letterEntropyReal letterEntropy
  congr 2
  calc
    _ = ∫⁻ _ : Ω, entropy (letterLaw μ A) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_all_iff.mpr he] with x hx
      exact congrArg entropy (funext hx)
    _ = _ := by simp

theorem conditionalBinaryEntropy : conditionalBinaryEntropyStatement := by
  intro Ω m μ _ G D hG hD
  let _ : MeasurableSpace Ω := m
  classical
  let A : Ω → Bool := fun x => @decide (x ∈ D) (Classical.propDecidable _)
  have htrue : A ⁻¹' {true} = D := by ext x; simp [A]
  have hfalse : A ⁻¹' {false} = Dᶜ := by ext x; simp [A]
  have hA : Measurable[m] A := by
    refine @measurable_to_countable' Bool Ω _ _ m A ?_
    intro b
    cases b
    · rw [hfalse]; exact hD.compl
    · rw [htrue]; exact hD
  have he := law_eq_condExp (m := m) (μ := μ) (G := G) hA true
  have he' : (fun x => conditionalLaw (m := m) μ G A x true) =ᵐ[μ]
      μ[D.indicator (1 : Ω → ℝ) | G] := by
    simpa only [atom, htrue] using he
  change EntropySpec.conditionalEntropyBits (m := m) μ G A = _
  unfold EntropySpec.conditionalEntropyBits
  have hreal : conditionalEntropyReal (m := m) μ G A = ∫ x, entropyReal (conditionalLaw (m := m) μ G A x) ∂μ :=
    OrdinaryV89.conditionalEntropyReal_eq_integral (m := m) μ hG A (conditionalFinite (m := m) μ G A)
  rw [hreal, ← integral_div]
  apply integral_congr_ae
  filter_upwards [he', OrdinaryV89.conditionalLaw_ae_isProbabilityVector (m := m) μ hG hA] with x hx hp
  have hs := OrdinaryV89.IsProbabilityVector.tsum_eq_one hp
  rw [tsum_fintype, Fintype.sum_bool] at hs
  rw [entropyRealSum hp.1 (OrdinaryV89.IsProbabilityVector.le_one hp), Fintype.sum_bool]
  unfold EntropySpec.binaryEntropy
  have hfalseMass : conditionalLaw (m := m) μ G A x false = 1 - conditionalLaw (m := m) μ G A x true := by
    change conditionalLaw (m := m) μ G A x true + conditionalLaw (m := m) μ G A x false = 1 at hs
    linarith
  change (Real.negMulLog (conditionalLaw (m := m) μ G A x true) +
    Real.negMulLog (conditionalLaw (m := m) μ G A x false)) / Real.log 2 = _
  rw [← hx, hfalseMass]

theorem conditionalEntropySupportBound : conditionalEntropySupportBoundStatement := by
  intro Ω α m ma _ _ μ _ G A hG hA
  let _ : MeasurableSpace Ω := m
  let : Fintype α := Fintype.ofFinite α
  classical
  let k (x : Ω) := (Function.support (conditionalLaw (m := m) μ G A x)).ncard
  have hk : Measurable (fun x => (k x : ℝ)) := by
    have he (x) : (k x : ℝ) = ∑ a : α, if conditionalLaw (m := m) μ G A x a ≠ 0 then 1 else 0 := by
      have hs : Function.support (conditionalLaw (m := m) μ G A x) =
          ↑(Finset.univ.filter fun a => conditionalLaw (m := m) μ G A x a ≠ 0) := by
        ext a
        simp [Function.mem_support]
      dsimp only [k]
      rw [hs, Set.ncard_coe_finset, Finset.natCast_card_filter]
    simp_rw [he]
    apply Finset.measurable_sum
    intro a _
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (((OrdinaryV89.conditionalLaw_measurable (m := m) μ G A a).mono hG le_rfl)
      (measurableSet_singleton 0)).compl
  let f (x : Ω) := Real.log (k x : ℝ)
  have hf : Measurable f := Real.measurable_log.comp hk
  have hn (x) : 0 ≤ f x := by
    by_cases hx : k x = 0
    · simp [f, hx]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx)
  have hfb (x) : f x ≤ Real.log (Fintype.card α + 1 : ℝ) := by
    by_cases hx : k x = 0
    · simpa [f, hx] using Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)] : 1 ≤ (Fintype.card α + 1 : ℝ))
    · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hx)
      have hz : k x ≤ Fintype.card α := by
        simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card (Function.support (conditionalLaw (m := m) μ G A x))
      exact_mod_cast hz.trans (Nat.le_succ _)
  have hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (lintegral_const_lt_top
      (ENNReal.ofReal_ne_top (r := Real.log (Fintype.card α + 1 : ℝ)))).ne
      (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hfb x))
  change (conditionalEntropy (m := m) μ G A).toReal / Real.log 2 ≤
    ∫ x, f x / Real.log 2 ∂μ
  rw [integral_div]
  apply div_le_div_of_nonneg_right _ logTwoPos.le
  rw [← show (∫ x, (ENNReal.ofReal (f x)).toReal ∂μ) = ∫ x, f x ∂μ by
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => ENNReal.toReal_ofReal (hn x))]
  rw [integral_toReal hf.ennreal_ofReal.aemeasurable (Filter.Eventually.of_forall fun _ =>
    ENNReal.ofReal_lt_top)]
  exact ENNReal.toReal_mono hfin (OrdinaryV89.ApEntropy.conditionalSupportBound (m := m) μ hG hA)

private theorem entropyLawMeasurable {Ω α : Type*} [m : MeasurableSpace Ω] [Finite α]
    (μ : Measure Ω) {G : MeasurableSpace Ω} (A : Ω → α) (hG : G ≤ m) :
    Measurable[m] (fun x => entropy (conditionalLaw (m := m) μ G A x)) := by
  let _ : MeasurableSpace Ω := m
  unfold entropy
  exact Measurable.tsum fun a =>
    (Real.continuous_negMulLog.measurable.comp
      ((OrdinaryV89.conditionalLaw_measurable (m := m) μ G A a).mono hG le_rfl)).ennreal_ofReal

theorem conditionalEntropyGivenFibres : conditionalEntropyGivenFibresStatement := by
  intro Ω α β m ma _ _ mb _ _ μ _ A B hA hB
  let _ : MeasurableSpace Ω := m
  let G := mb.comap B
  let S (b : β) := B ⁻¹' {b}
  let q (b : β) (a : α) := (μ (S b ∩ A ⁻¹' {a})).toReal / (μ (S b)).toReal
  let p := conditionalLaw (m := m) μ G A
  have hG : G ≤ m := hB.comap_le
  have hSG (b : β) : MeasurableSet[G] (S b) :=
    ⟨{b}, measurableSet_singleton b, rfl⟩
  have hS (b : β) : MeasurableSet[m] (S b) := hG _ (hSG b)
  have hconst {b : β} {x y : Ω} (hx : x ∈ S b) (hy : y ∈ S b) (a : α) : p x a = p y a := by
    obtain ⟨t, _, ht⟩ := MeasurableSpace.measurableSet_comap.mp
      (OrdinaryV89.conditionalLaw_measurable (m := m) μ G A a (measurableSet_singleton (p y a)))
    have hy' : y ∈ B ⁻¹' t := ht.symm ▸ (Set.mem_singleton (p y a))
    have he : B x = B y := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
    have hx' : x ∈ B ⁻¹' t := by simpa only [Set.mem_preimage, he] using hy'
    have hx'' : x ∈ (fun y => p y a) ⁻¹' {p y a} := ht ▸ hx'
    exact hx''
  have hq {b : β} (hb : μ (S b) ≠ 0) {x : Ω} (hx : x ∈ S b) : p x = q b := by
    funext a
    have he := OrdinaryV89.conditionalLaw_setLIntegral (m := m) μ hG hA a (hSG b)
    change (∫⁻ y in S b, ENNReal.ofReal (p y a) ∂μ) = _ at he
    rw [setLIntegral_congr_fun (hS b) (fun y hy => congrArg ENNReal.ofReal (hconst hy hx a)),
      lintegral_const, Measure.restrict_apply_univ] at he
    have hr := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ p x a from ENNReal.toReal_nonneg)] at hr
    exact (eq_div_iff (ENNReal.toReal_ne_zero.mpr ⟨hb, measure_ne_top _ _⟩)).2 hr
  have hu : (⋃ b, S b) = Set.univ := by
    ext x
    exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_iUnion.mpr ⟨B x, rfl⟩⟩
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) :=
    fun _ _ hij => Set.pairwiseDisjoint_fiber B Set.univ (Set.mem_univ _) (Set.mem_univ _) hij
  unfold EntropySpec.conditionalEntropyGivenBits EntropySpec.conditionalEntropyBits
  change conditionalEntropyReal (m := m) μ G A / Real.log 2 =
    ∑ b, (μ (S b)).toReal * EntropySpec.entropyBits (q b)
  have hreal : conditionalEntropyReal (m := m) μ G A = ∫ x, entropyReal (p x) ∂μ :=
    OrdinaryV89.conditionalEntropyReal_eq_integral (m := m) μ hG A (conditionalFinite (m := m) μ G A)
  rw [hreal, ← integral_div]
  change ∫ x, entropyReal (p x) / Real.log 2 ∂μ = _
  have hi : Integrable (fun x => entropyReal (p x) / Real.log 2) μ := by
    exact (integrable_toReal_of_lintegral_ne_top
      (entropyLawMeasurable (m := m) μ A hG).aemeasurable (conditionalFinite (m := m) μ G A)).div_const _
  have hsplit : (∫ x, entropyReal (p x) / Real.log 2 ∂μ) =
      ∑ b, ∫ x in S b, entropyReal (p x) / Real.log 2 ∂μ := by
    simpa only [hu, Measure.restrict_univ] using
      integral_iUnion_fintype hS hd (fun b => hi.integrableOn (s := S b))
  rw [hsplit]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : μ (S b) = 0
  · simp [Measure.restrict_eq_zero.mpr hb, hb]
  · calc
      _ = ∫ _ in S b, entropyReal (q b) / Real.log 2 ∂μ := by
        apply setIntegral_congr_fun (hS b)
        intro x hx
        exact congrArg (fun v => entropyReal v / Real.log 2) (hq hb hx)
      _ = _ := by simp [EntropySpec.entropyBits, measureReal_def]

private theorem negMulLog_sum_le {ι : Type*} [Fintype ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
    Real.negMulLog (∑ i, z i) ≤ ∑ i, Real.negMulLog (z i) := by
  rw [Real.negMulLog, ← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : z i = 0
  · simp [hi]
  · rw [Real.negMulLog]
    exact mul_le_mul_of_nonpos_left (Real.log_le_log (lt_of_le_of_ne (hz i) (Ne.symm hi))
      (Finset.single_le_sum (fun j _ => hz j) (Finset.mem_univ i))) (neg_nonpos.mpr (hz i))

theorem entropyMixtureBounds : entropyMixtureBoundsStatement := by
  intro α β _ _ w p hw hp
  let q (a : α) := ∑ b, w b * p b a
  have hwSum : ∑ b, w b = 1 := by simpa only [tsum_fintype] using OrdinaryV89.IsProbabilityVector.tsum_eq_one hw
  have hpSum (b : β) : ∑ a, p b a = 1 := by
    simpa only [tsum_fintype] using OrdinaryV89.IsProbabilityVector.tsum_eq_one (hp b)
  have hq₀ (a : α) : 0 ≤ q a := Finset.sum_nonneg fun b _ => mul_nonneg (hw.1 b) ((hp b).1 a)
  have hq₁ (a : α) : q a ≤ 1 := by
    calc
      q a ≤ ∑ b, w b * 1 := Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (OrdinaryV89.IsProbabilityVector.le_one (hp b) a) (hw.1 b)
      _ = 1 := by simpa only [mul_one]
  change _ ≤ EntropySpec.entropyBits q ∧ EntropySpec.entropyBits q ≤ _
  unfold EntropySpec.entropyBits
  rw [entropyRealSum hq₀ hq₁, entropyRealSum hw.1 (OrdinaryV89.IsProbabilityVector.le_one hw)]
  simp_rw [fun b => entropyRealSum (hp b).1 (OrdinaryV89.IsProbabilityVector.le_one (hp b))]
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [← add_div]
  constructor <;> apply div_le_div_of_nonneg_right _ logTwoPos.le
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun a _ => Real.concaveOn_negMulLog.le_map_sum
      (fun b _ => hw.1 b) hwSum (fun b _ => (hp b).1 a)
  · calc
      ∑ a, Real.negMulLog (q a) ≤ ∑ a, ∑ b, Real.negMulLog (w b * p b a) :=
        Finset.sum_le_sum fun a _ => negMulLog_sum_le _ fun b => mul_nonneg (hw.1 b) ((hp b).1 a)
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          hpSum, one_mul]

end

end ShiftLimits
