import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingWeighted
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDecode
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingReport
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropyDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingModel
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDensity
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingJoint
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCell
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology ENNReal

namespace OrdinaryV89.CodingWeighted

open CodingModelSpec CodingObservableSpec CodingScaleSpec CodingWeightSpec
open CodingCodeSpec (Block)

noncomputable section

universe v
variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {P Q : PrefixModel Ω}

private theorem product_support {π₀ π law : DivisorLaw}
    (hmass : ∀ b, law.mass b = CodingBoundsSpec.productMass π₀ π b)
    {b : ℕ+} (hb : b ∈ law.mass.support) :
    ∃ e ∈ π₀.mass.support, ∃ a ∈ π.mass.support, e * a = b := by
  classical
  by_contra! h
  apply Finsupp.mem_support_iff.mp hb
  rw [hmass, CodingBoundsSpec.productMass]
  apply Finset.sum_eq_zero
  intro ea hea
  obtain ⟨he, ha⟩ := Finset.mem_product.mp hea
  exact ite_eq_right (h ea.1 he ea.2 ha)

private theorem restored_support {π₀ π law : DivisorLaw}
    (hmass : ∀ b, law.mass b = CodingBoundsSpec.productMass π₀ π b)
    {T₀ T₁ A X : ℝ} (hT₁ : 0 < T₁)
    (h₀ : ∀ e ∈ π₀.mass.support, T₀ ≤ (e.val : ℝ) ∧ (e.val : ℝ) ≤ 5 * T₀ / 4)
    (h₁ : ∀ a ∈ π.mass.support, T₁ ≤ (a.val : ℝ) ∧ (a.val : ℝ) ≤ A)
    (hA : A ≤ 8 * T₁ / 5) (hX : 5 * T₀ / 4 * A ≤ X) :
    ∀ b ∈ law.mass.support,
      T₀ * T₁ ≤ (b.val : ℝ) ∧ (b.val : ℝ) ≤ 2 * (T₀ * T₁) ∧ (b.val : ℝ) ≤ X := by
  intro b hb
  obtain ⟨e, he, a, ha, rfl⟩ := product_support hmass hb
  obtain ⟨he₀, he₁⟩ := h₀ e he
  obtain ⟨ha₀, ha₁⟩ := h₁ a ha
  have hepos : 0 ≤ (e.val : ℝ) := Nat.cast_nonneg _
  have hapos : 0 ≤ (a.val : ℝ) := Nat.cast_nonneg _
  have hc : ((e * a).val : ℝ) = (e.val : ℝ) * (a.val : ℝ) := by
    change ((e.val * a.val : ℕ) : ℝ) = _
    exact Nat.cast_mul _ _
  rw [hc]
  have hupper := mul_le_mul he₁ ha₁ hapos (hepos.trans he₁)
  refine ⟨?_, ?_, hupper.trans hX⟩
  · exact mul_le_mul he₀ ha₀ hT₁.le (Nat.cast_nonneg _)
  · calc
      _ ≤ 5 * T₀ / 4 * A := hupper
      _ ≤ 5 * T₀ / 4 * (8 * T₁ / 5) :=
        mul_le_mul_of_nonneg_left hA (hepos.trans he₁)
      _ = _ := by ring

omit mΩ in
private theorem conditionalEntropy_reindex {α β : Type*} {m : MeasurableSpace Ω}
    (μ : Measure[m] Ω) (G : MeasurableSpace Ω) (msg : Ω → α) (e : α ≃ β) :
    @ApEntropyDefsSpec.conditionalEntropyReal β Ω m μ G (e ∘ msg) = @ApEntropyDefsSpec.conditionalEntropyReal α Ω m μ G msg := by
  classical
  unfold ApEntropyDefsSpec.conditionalEntropyReal ApEntropyDefsSpec.conditionalEntropy
  congr 1
  apply lintegral_congr
  intro x
  unfold ApEntropyDefsSpec.entropy
  refine (e.tsum_eq _).symm.trans ?_
  congr 1
  funext a
  have hpre : (e ∘ msg) ⁻¹' {e a} = msg ⁻¹' {a} := by
    ext y
    simp [e.injective.eq_iff]
  simp only [ApEntropyDefsSpec.conditionalLaw, hpre]

omit mΩ in
private theorem conditionalEntropy_trim {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α]
    {m₁ m₂ G : MeasurableSpace Ω} (h₁₂ : m₁ ≤ m₂) (hG : G ≤ m₁)
    (μ : Measure[m₂] Ω) [@IsFiniteMeasure Ω m₂ μ]
    {msg : Ω → α} (hmsg : Measurable[m₁] msg) :
    @ApEntropyDefsSpec.conditionalEntropyReal α Ω m₂ μ G msg =
      @ApEntropyDefsSpec.conditionalEntropyReal α Ω m₁ (μ.trim h₁₂) G msg := by
  classical
  let ν := μ.trim h₁₂
  let hG₂ := hG.trans h₁₂
  let I (a : α) : Ω → ℝ≥0∞ := Set.indicator (msg ⁻¹' {a}) (fun _ => 1)
  have hI (a : α) : Measurable[m₁] (I a) :=
    measurable_const.indicator (hmsg (measurableSet_singleton a))
  have hcond (a : α) : ν⁻[I a|G] =ᵐ[μ] μ⁻[I a|G] := by
    refine ae_eq_condLExp hG₂ μ (I a) (by fun_prop) ?_
    intro s hs
    rw [← setLIntegral_trim h₁₂ (by fun_prop : Measurable[m₁] (ν⁻[I a|G])) (hG s hs),
      setLIntegral_condLExp hG ν _ hs, setLIntegral_trim h₁₂ (hI a) (hG s hs)]
  have hprob : ∀ᵐ x ∂μ, ∀ a, ν⁻[I a|G] x = μ⁻[I a|G] x :=
    ae_all_iff.mpr hcond
  unfold ApEntropyDefsSpec.conditionalEntropyReal ApEntropyDefsSpec.conditionalEntropy
  congr 1
  calc
    _ = ∫⁻ x, entropy (@ApEntropyDefsSpec.conditionalLaw α Ω m₁ ν G msg x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hprob] with x hx
      congr 1
      funext a
      exact congrArg ENNReal.toReal (hx a).symm
    _ = _ := by
      symm
      apply lintegral_trim h₁₂
      let : MeasurableSpace Ω := m₁
      unfold ApEntropyDefsSpec.entropy
      apply Measurable.tsum
      intro a
      exact ENNReal.measurable_ofReal.comp
        (Real.continuous_negMulLog.measurable.comp
          ((OrdinaryV89.conditionalLaw_measurable ν G msg a).mono hG le_rfl))

/-- Restore units for one decoded block, retaining the same word on the same
sample space and the same weight after multiplying the independent laws. -/
private def restoreBlock {T₀ : Cutoff} (r : Rescales P Q T₀.val T₀.property)
    {O' : Observable Q} (H : ℕ) (N : ℕ+) (C : ℝ)
    (w : CodingDrawsSpec.Marks H C) (ξ s : ℝ) (t : Cutoff)
    {F G : Finset Nat.Primes} (π₀ π law : DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff F) (w₁ : CodingWeightSpec.Cutoff G) (M : ℝ)
    (hmass : ∀ b, law.mass b = CodingBoundsSpec.productMass π₀ π b)
    (huses : law.usesPrimes (F ∪ G))
    (hweight : ∀ z, weight law (CodingBoundsSpec.productCutoff wIn w₁) z =
      weight π₀ wIn z * weight π w₁ z)
    (hT₀ : 1 ≤ T₀.val) (ht : 1 ≤ t.val)
    (he : ∀ e ∈ π₀.mass.support, T₀.val ≤ (e.val : ℝ) ∧ (e.val : ℝ) ≤ 5 * T₀.val / 4)
    {A : ℝ} (ha : ∀ a ∈ π.mass.support, t.val ≤ (a.val : ℝ) ∧ (a.val : ℝ) ≤ A)
    (hA : A ≤ 8 * t.val / 5)
    (hsize : 5 * T₀.val / 4 * A ≤ (N.val : ℝ) ^ (1 / 4 : ℝ))
    (hprimes : ∀ p ∈ F ∪ G, p.val ≤ N.val)
    (hM : 1 ≤ M) (hM' : M ≤ (N.val : ℝ) ^ (1 / 8 : ℝ))
    (hbound : ∀ z, weight π₀ wIn z * weight π w₁ z ≤ M)
    (hmsg : Measurable[Q.toPrefixData.completedSpace] (CodingReportSpec.message O' H N C w s))
    (hdecode : (∀ y i, |CodingDecodeSpec.decoded O' H N C w ξ s y i| ≤ 1) ∧
      Measurable[CodingDecodeSpec.decoderInformation O' H N C w s]
        (CodingDecodeSpec.decoded O' H N C w ξ s)) :
    {D : Block P N //
      (∀ z, CodingCodeSpec.blockWeight D z = weight π₀ wIn z * weight π w₁ z) ∧
      CodingCodeSpec.cutoffMass D =
        ∫ z, (CodingBoundsSpec.productCutoff wIn w₁).toFun z ∂ProfiniteInt.haar ∧
      (∀ O : Observable P, (∀ j, letter O' j = letter O j) →
        CodingCodeSpec.error D O 2 = CodingDecodeSpec.weightedError O' H N C w ξ s t
          (fun z => weight π₀ wIn z * weight π w₁ z)) ∧
      ∀ ht : Q.M t ≪ Q.toPrefixData.reference,
        CodingCodeSpec.messageEntropy D =
          @ApEntropyDefsSpec.conditionalEntropyReal _ Ω Q.toPrefixData.completedSpace
            (CodingInvariantSpec.completedPrefix Q.toPrefixData t ht)
            (Q.toPrefixData.lowPrimeInformation N.val) (CodingReportSpec.message O' H N C w s)} := by
  classical
  let msg := CodingReportSpec.message O' H N C w s
  let e := Fintype.equivFin (CodingReportSpec.Slot N → Option ↥(CodingVersionsSpec.alphabet O'))
  have henc : Measurable e := measurable_of_countable _
  have hinv : Measurable e.symm := measurable_of_countable _
  let block : Block P N := {
    T := scaledCutoff T₀.val T₀.property t
    T_ge_one := one_le_mul_of_one_le_of_one_le hT₀ ht
    law := law
    support_bounds := restored_support hmass t.property he ha hA hsize
    primes := F ∪ G
    primes_le := hprimes
    uses_primes := huses
    w₀ := CodingBoundsSpec.productCutoff wIn w₁
    M := M
    M_ge_one := hM
    M_le := hM'
    weight_le := fun z => (hweight z).trans_le (hbound z)
    alphabetSize := _
    C := e ∘ msg
    measurable_C := by
      have hm := henc.comp hmsg
      rw [r.completed] at hm
      exact hm
    B := CodingDecodeSpec.decoded O' H N C w ξ s
    bounded_B := hdecode.1
    readable_B := by
      have hcomap : MeasurableSpace.comap msg inferInstance =
          MeasurableSpace.comap (e ∘ msg) inferInstance := by
        apply le_antisymm
        · calc
            _ = MeasurableSpace.comap (e.symm ∘ (e ∘ msg)) inferInstance := by
              congr 1
              exact funext fun x => (e.symm_apply_apply (msg x)).symm
            _ = MeasurableSpace.comap (e ∘ msg)
                  (MeasurableSpace.comap e.symm inferInstance) :=
              MeasurableSpace.comap_comp.symm
            _ ≤ _ := MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hinv)
        · rw [← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp henc)
      have hm := hdecode.2
      change Measurable[Q.toPrefixData.lowPrimeInformation N.val ⊔
        MeasurableSpace.comap msg inferInstance] _ at hm
      rw [r.low_prime, hcomap] at hm
      exact hm.eventuallyMeasurable }
  refine ⟨block, hweight, rfl, ?_, ?_⟩
  · intro O hletter
    unfold CodingCodeSpec.error CodingDecodeSpec.weightedError PrefixData.expectation
    change (∫ x, _ ∂P.M (scaledCutoff T₀.val T₀.property t)) = _
    rw [← r.prefix_law t]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      apply congrArg (fun S : ℝ => S / (N.val : ℝ))
      apply Finset.sum_congr rfl
      intro i _
      simp only [CodingCodeSpec.blockWeight, block, word, ← hletter,
        ← r.residue, hweight, sq_abs]
  · intro ht
    let μ := (Q.M t).completion
    let hμ : IsFiniteMeasure μ := ⟨by
      change Q.M t Set.univ < ⊤
      rw [(Q.probability t).measure_univ]
      exact ENNReal.one_lt_top⟩
    have hG' := CodingModel.information_le_completed Q.toPrefixData N.val
    have hsub : Q.toPrefixData.completedSpace ≤
        inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (Q.M t))) :=
      fun _ ⟨V, hV, heq⟩ => ⟨V, hV, ht.ae_le heq⟩
    have hsame : @ApEntropyDefsSpec.conditionalEntropyReal _ Ω
        (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M block.T))))
        (P.M block.T).completion (P.toPrefixData.lowPrimeInformation N.val) (e ∘ msg) =
        ApEntropyDefsSpec.conditionalEntropyReal μ (Q.toPrefixData.lowPrimeInformation N.val) (e ∘ msg) := by
      have hprefix : P.M block.T = Q.M t := (r.prefix_law t).symm
      let f (ν : Measure[mΩ] Ω) (G : MeasurableSpace Ω) :=
        @ApEntropyDefsSpec.conditionalEntropyReal _ Ω
          (inferInstanceAs (MeasurableSpace (@NullMeasurableSpace Ω mΩ ν)))
          ν.completion G (e ∘ msg)
      exact (congrArg (fun ν => f ν (P.toPrefixData.lowPrimeInformation N.val)) hprefix).trans
        (congrArg (f (Q.M t)) (r.low_prime N.val).symm)
    exact hsame.trans ((conditionalEntropy_reindex μ (Q.toPrefixData.lowPrimeInformation N.val)
      msg e).trans (@conditionalEntropy_trim Ω _ _ _ _ _ _ _ hsub hG' μ hμ msg hmsg))

private theorem code_of_eventual_blocks {O : Observable P} {κ : ℝ} (hκ : 0 < κ)
    {length : ℕ → ℕ} (hN : Tendsto length atTop atTop)
    {error mass : ℕ → ℝ} {primes : ℕ → Finset Nat.Primes}
    (herror : Tendsto error atTop (𝓝 0)) (hmass : Tendsto mass atTop (𝓝 1))
    (hprimes : ∀ bound, ∀ᶠ n in atTop, primesAbove (primes n) bound)
    (hblocks : ∀ᶠ n in atTop, ∃ (N : ℕ+) (B : Block P N),
      N.val = length n ∧ B.primes = primes n ∧ CodingCodeSpec.cutoffMass B = mass n ∧
      CodingCodeSpec.error B O 2 = error n ∧ CodingCodeSpec.entropySaving B κ) :
    ∃ (length' : ℕ → ℕ+) (D : ∀ j, Block P (length' j)),
      CodingCodeSpec.squaredCode O D κ := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hblocks
  let f (j : ℕ) := j + k
  have hf : Tendsto f atTop atTop := tendsto_atTop_mono (fun j => Nat.le_add_right j k) tendsto_id
  choose N D hLen hPrime hMass hError hSave using
    fun j : ℕ => hk (f j) (Nat.le_add_left k j)
  refine ⟨N, D, hκ, ⟨?_, ?_, ?_⟩, hSave, ?_⟩
  · exact (hN.comp hf).congr fun j => (hLen j).symm
  · intro bound
    filter_upwards [hf.eventually (hprimes bound)] with j hj
    rwa [hPrime]
  · exact (hmass.comp hf).congr fun j => (hMass j).symm
  · exact (herror.comp hf).congr fun j => (hError j).symm

open CodingDrawsSpec CodingCellSpec CodingDensitySpec
open ProbabilityTheory

private theorem conditional_logCell {H k : ℕ} {C : ℝ} {π : DivisorLaw}
    (hzero : CodingCellSpec.productLaw H C {0} = 0)
    (hπ : IsConditional H C
      (Set.Ico ((k : ℝ) / (2 * logLogHeight H)) (((k : ℝ) + 1) / (2 * logLogHeight H))) π) :
    ∀ a : ℕ+, π.mass a =
      (cond (CodingCellSpec.productLaw H C) (logCell H k) {(a.val : ℕ)}).toReal := by
  intro a
  have hevent : CodingDensitySpec.productLaw H C
      (logEvent (Set.Ico ((k : ℝ) / (2 * logLogHeight H))
        (((k : ℝ) + 1) / (2 * logLogHeight H)))) =
        CodingCellSpec.productLaw H C (logCell H k) := by
    have hsub : logCell H k ⊆ logEvent
        (Set.Ico ((k : ℝ) / (2 * logLogHeight H)) (((k : ℝ) + 1) / (2 * logLogHeight H))) :=
      fun _ ha => ha.2
    apply le_antisymm _ (measure_mono hsub)
    have hu : logEvent (Set.Ico ((k : ℝ) / (2 * logLogHeight H))
        (((k : ℝ) + 1) / (2 * logLogHeight H))) ⊆ logCell H k ∪ {0} := by
      intro a ha
      rcases Nat.eq_zero_or_pos a with rfl | hp
      · exact Or.inr rfl
      · exact Or.inl ⟨hp, ha⟩
    change CodingDensitySpec.productLaw H C {0} = 0 at hzero
    exact (measure_mono hu).trans ((measure_union_le _ _).trans_eq (by rw [hzero, add_zero]))
  have hinter : ({a.val} : Set ℕ) ∩ logEvent
      (Set.Ico ((k : ℝ) / (2 * logLogHeight H)) (((k : ℝ) + 1) / (2 * logLogHeight H))) =
        {a.val} ∩ logCell H k := by
    ext b
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, logEvent, Set.mem_ofPred_eq, logCell]
    constructor
    · rintro ⟨rfl, hb⟩
      exact ⟨rfl, a.property, hb⟩
    · rintro ⟨rfl, _, hb⟩
      exact ⟨rfl, hb⟩
  rw [hπ a, hinter, hevent, cond_apply' (measurableSet_singleton _) _, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul, Set.inter_comm (logCell H k)]
  rfl

open private productLaw_support from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCell

private theorem cell_divisor_law {C D : ℝ} (hD : 1 < D) (hCD : D + 20 < C) :
    ∀ᶠ H : ℕ in atTop, ∀ k : ℕ,
      IsProbabilityMeasure (CodingCellSpec.productLaw H C) →
      ENNReal.ofReal ((logHeight H ^ 2)⁻¹) ≤ CodingCellSpec.productLaw H C (logCell H k) →
      ∃ π : DivisorLaw, substantial H C
        (Set.Ico ((k : ℝ) / (2 * logLogHeight H)) (((k : ℝ) + 1) / (2 * logLogHeight H))) ∧
        IsConditional H C
          (Set.Ico ((k : ℝ) / (2 * logLogHeight H)) (((k : ℝ) + 1) / (2 * logLogHeight H))) π ∧
        π.usesPrimes (pool H C ∪ auxiliaryPrimes H) ∧
        ∀ a : ℕ+, π.mass a =
          (cond (CodingCellSpec.productLaw H C) (logCell H k) {(a.val : ℕ)}).toReal := by
  filter_upwards [CodingDensity.conditionalLaw C D hD hCD,
    CodingBins.validDraws C D hD hCD, CodingBins.multiplierSizes C D hD hCD] with H hcond hdraw hsize
  intro k hμ hprob
  let : IsProbabilityMeasure (CodingCellSpec.productLaw H C) := hμ
  obtain ⟨hb, hp, _, _, hm, hd, _⟩ := hdraw
  let : IsProbabilityMeasure (multiplierLaw H C (walkLength H C)) := hm _
  let : IsProbabilityMeasure (auxiliaryLaw H) := hd
  have hz : CodingCellSpec.productLaw H C {0} = 0 := by
    have ha := productLaw_support hb hp (fun b hb d hd => hsize.2.2 b hb d hd)
    have hpos : ∀ᵐ a : ℕ ∂CodingCellSpec.productLaw H C, a ∉ ({0} : Set ℕ) :=
      ha.mono fun a h => by simpa using h.1.ne'
    simpa only [not_not, Set.ofPred_mem_eq] using (ae_iff.mp hpos)
  have hs : substantial H C
      (Set.Ico ((k : ℝ) / (2 * logLogHeight H)) (((k : ℝ) + 1) / (2 * logLogHeight H))) := by
    unfold substantial
    rw [inv_pow]
    have hm := ENNReal.toReal_mono (measure_ne_top _ _) hprob
    rw [ENNReal.toReal_ofReal (by positivity)] at hm
    refine hm.trans (ENNReal.toReal_mono ?_ (measure_mono (fun _ ha => ha.2)))
    change CodingCellSpec.productLaw H C _ ≠ ⊤
    exact measure_ne_top _ _
  obtain ⟨π, hπ, hp⟩ := hcond _ hs
  exact ⟨π, hs, hπ, hp, conditional_logCell hz hπ⟩

private theorem support_of_conditional {H k : ℕ} {C : ℝ} {π : DivisorLaw}
    (hπ : ∀ a : ℕ+, π.mass a =
      (cond (CodingCellSpec.productLaw H C) (logCell H k) {(a.val : ℕ)}).toReal)
    {p : ℕ → Prop} (hp : ∀ᵐ a ∂cond (CodingCellSpec.productLaw H C) (logCell H k), p a) :
    ∀ a ∈ π.mass.support, p a.val := by
  intro a ha
  by_contra h
  have hz : cond (CodingCellSpec.productLaw H C) (logCell H k) {a.val} = 0 :=
    measure_mono_null (by simpa using h) (ae_iff.mp hp)
  exact Finsupp.mem_support_iff.mp ha (by simp [hπ a, hz])

private theorem restored_size {H N : ℕ} {T₀ T₁ : ℝ}
    (hH : 0 < (H : ℝ)) (hL : 16 ≤ logHeight H)
    (hℓ : 2 ≤ logLogHeight H) (hT₀ : 0 < T₀) (ht : 1 ≤ T₁)
    (h₀ : Real.log T₀ ≤ logHeight H / 16)
    (h₁ : (H : ℝ) * T₁ ≤ N)
    (hN : Real.log N ≤ 1.002 * logHeight H) :
    T₁ * Real.exp (1 / (2 * logLogHeight H)) ≤ 8 * T₁ / 5 ∧
    5 * T₀ / 4 * (T₁ * Real.exp (1 / (2 * logLogHeight H))) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hT₁ : 0 < T₁ := zero_lt_one.trans_le ht
  have hNpos := (mul_pos hH hT₁).trans_le h₁
  have hlog := Real.log_le_log (mul_pos hH hT₁) h₁
  rw [Real.log_mul hH.ne' hT₁.ne'] at hlog
  have hℓ' : 0 < 2 * logLogHeight H := by linarith
  have hi : 1 / (2 * logLogHeight H) ≤ 1 / 2 := by
    apply (div_le_iff₀ hℓ').mpr
    linarith
  have hlog₂ : logHeight H ≤ Real.log N := by
    change logHeight H + Real.log T₁ ≤ Real.log N at hlog
    linarith [Real.log_nonneg ht]
  refine ⟨?_, ?_⟩
  · apply le_of_lt
    have hexp : Real.exp (1 / (2 * logLogHeight H)) < 8 / 5 := by
      have hc : 1 / (2 * logLogHeight H) ≤ 1 / 4 := by
        apply (div_le_iff₀ hℓ').mpr
        linarith
      apply (Real.exp_lt_exp.mpr (show 1 / (2 * logLogHeight H) < Real.log (8 / 5) from ?_)).trans_eq
        (Real.exp_log (by norm_num))
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 8)
      rw [show (5 / 8 : ℝ) = (8 / 5)⁻¹ by norm_num, Real.log_inv] at hh
      linarith
    linarith [mul_lt_mul_of_pos_left hexp hT₁]
  · have hlog54 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (5 / 4 : ℝ))
    rw [Real.rpow_def_of_pos hNpos, ← Real.log_le_iff_le_exp (by positivity),
      Real.log_mul (by positivity : 5 * T₀ / 4 ≠ 0) (by positivity),
      Real.log_mul hT₁.ne' (Real.exp_pos _).ne', Real.log_exp,
      show 5 * T₀ / 4 = (5 / 4) * T₀ by ring,
      Real.log_mul (by norm_num : (5 / 4 : ℝ) ≠ 0) hT₀.ne']
    change logHeight H + Real.log T₁ ≤ Real.log N at hlog
    linarith


private theorem diagonal_seed_bounds {α : Type*} {l : Filter α}
    {H : α → ℕ} {T M F : α → ℝ}
    (hH : Tendsto H l atTop) (hT : ∀ n, 1 ≤ T n) (hM : ∀ n, 1 ≤ M n)
    (h : Tendsto (fun n => Real.log (2 + T n * M n * max 1 (F n)) / logHeight (H n))
      l (𝓝 0)) :
    Tendsto (fun n => Real.log (M n) / logHeight (H n)) l (𝓝 0) ∧
      ∀ᶠ n in l, 0 < (H n : ℝ) ∧ 16 ≤ logHeight (H n) ∧ 2 ≤ logLogHeight (H n) ∧
        Real.log (T n) ≤ logHeight (H n) / 16 ∧ F n ≤ H n := by
  have hL : Tendsto (fun n => logHeight (H n)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hH)
  have hℓ : Tendsto (fun n => logLogHeight (H n)) l atTop :=
    Real.tendsto_log_atTop.comp hL
  have hmono (n : α) :
      Real.log (T n) ≤ Real.log (2 + T n * M n * max 1 (F n)) ∧
      Real.log (M n) ≤ Real.log (2 + T n * M n * max 1 (F n)) ∧
      Real.log (max 1 (F n)) ≤ Real.log (2 + T n * M n * max 1 (F n)) := by
    have hF : 1 ≤ max 1 (F n) := le_max_left _ _
    have hTM : 1 ≤ T n * M n := one_le_mul_of_one_le_of_one_le (hT n) (hM n)
    have hT' : 0 < T n := zero_lt_one.trans_le (hT n)
    have hM' : 0 < M n := zero_lt_one.trans_le (hM n)
    have hF' : 0 < max 1 (F n) := zero_lt_one.trans_le hF
    have hF'' := le_mul_of_one_le_left hF'.le hTM
    have hT'' := le_mul_of_one_le_right hT'.le (hM n)
    have hM'' := le_mul_of_one_le_left hM'.le (hT n)
    have hmul := le_mul_of_one_le_right (zero_le_one.trans hTM) hF
    exact ⟨Real.log_le_log hT' (by linarith), Real.log_le_log hM' (by linarith),
      Real.log_le_log hF' (by linarith)⟩
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_, ?_⟩
  · filter_upwards [hL.eventually_gt_atTop 0] with n hn
    exact div_nonneg (Real.log_nonneg (hM n)) hn.le
  · filter_upwards [hL.eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (hmono n).2.1 hn.le
  · filter_upwards [hL.eventually_ge_atTop 16, hℓ.eventually_ge_atTop 2,
      hH.eventually_gt_atTop 0, h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/16))]
      with n hLₙ hℓₙ hHₙ hsmall
    have hHpos : 0 < (H n : ℝ) := Nat.cast_pos.mpr hHₙ
    have hLpos : 0 < logHeight (H n) := by linarith
    have hsmall' := (div_lt_iff₀ hLpos).mp hsmall
    have hmax := (hmono n).2.2.trans (le_of_lt hsmall')
    refine ⟨hHpos, hLₙ, hℓₙ, (hmono n).1.trans (by linarith), (le_max_right 1 _).trans ?_⟩
    apply (Real.log_le_log_iff (zero_lt_one.trans_le (le_max_left 1 _)) hHpos).mp
    change Real.log (max 1 (F n)) ≤ logHeight (H n)
    linarith

private theorem cutoffMass_tendsto {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    {m : ℕ → ℝ} (hlo : ∀ j, 1 - η j ≤ m j) (hhi : ∀ j, m j ≤ 1) :
    Tendsto m atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub hη) tendsto_const_nhds hlo hhi

open CodingDecodeSpec (DecodeStatement DiagonalStatement CellMeanStatement)
open CodingReportSpec (ReportStatement SavingStatement)
open CodingSeedSpec (Seed HasSeeds)

/-- Assembly using the report estimate and its numerical entropy saving. -/
theorem weighted : CodingWeightedSpec.WeightedStatement.{v} := by
  classical
  obtain ⟨c, hc, hc', localize⟩ := CodingCell.localize.{v}
  let τ := c / 100
  let D := 8 / τ + 1
  let C := D + 21
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hD : 1 < D := by
    dsimp [D]
    have : 0 < 8 / τ := by positivity
    linarith
  have hDτ : 8 < D * τ := by
    dsimp [D]
    rw [add_mul, div_mul_cancel₀ _ hτ.ne']
    linarith
  have hCD : D + 20 < C := by dsimp [C]; linarith
  obtain ⟨κ, hκ, hsave⟩ := CodingReport.entropySaving C D hD hCD
  refine ⟨κ, hκ, ?_⟩
  intro Ω mΩ P O hseed
  obtain ⟨η, seed, hηanti, hη, hseedPrime⟩ := hseed
  obtain ⟨Q, O', H, k, hQ, hH, hgrowth, _, hcellRisk, hN, hcell⟩ :=
    localize O seed hηanti hη hseedPrime D C (show 8 / τ < 8 / τ + 1 by linarith) hCD
  let N (n : ℕ) : ℕ := ⌈(H n : ℝ) * cellLeft (H n) (k n)⌉₊
  let t (n : ℕ) : CodingModelSpec.Cutoff :=
    ⟨cellLeft (H n) (k n), Real.exp_pos _⟩
  let F (n : ℕ) := (seed n).primes
  let G (n : ℕ) := pool (H n) C ∪ auxiliaryPrimes (H n)
  let E (n : ℕ) := logCell (H n) (k n)
  let cell (n : ℕ) : Set ℝ :=
    Set.Ico ((k n : ℝ) / (2 * logLogHeight (H n)))
      (((k n : ℝ) + 1) / (2 * logLogHeight (H n)))
  let μ (n : ℕ) := CodingCellSpec.productLaw (H n) C
  have ht (n : ℕ) : 1 ≤ (t n).val := (hcell n).2.2.2.2.2.1
  have hceil (n : ℕ) : (H n : ℝ) * (t n).val ≤ N n := Nat.le_ceil _
  have hHN (n : ℕ) : H n ≤ N n :=
    Nat.cast_le.mp ((le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ H n) (ht n)).trans (hceil n))
  have hμ (n : ℕ) : IsProbabilityMeasure (μ n) := (hcell n).2.2.1
  have hprob (n : ℕ) : ENNReal.ofReal ((logHeight (H n) ^ 2)⁻¹) ≤ μ n (E n) :=
    (hcell n).2.2.2.1
  obtain ⟨hM₀, hsmall⟩ := diagonal_seed_bounds hH (fun n => (seed n).T₀_ge_one)
    (fun n => (seed n).M₀_ge_one) hgrowth
  have hμpos : ∀ᶠ n in atTop, μ n (E n) ≠ 0 := by
    filter_upwards [hsmall] with n hn hz
    have h := hprob n
    rw [hz] at h
    have hL : 0 < logHeight (H n) := lt_of_lt_of_le (by norm_num) hn.2.1
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < (logHeight (H n) ^ 2)⁻¹))) h
  obtain ⟨w, ξ, hwξ, htail, hfixed, _⟩ :=
    CodingJoint.chooseMarksWindow Q O' F (fun n => (seed n).π₀) (fun n => (seed n).wIn)
      H k C D τ hD hCD hτ hDτ hH hμpos hcellRisk
  have hexlaw : ∀ᶠ n in atTop, ∃ π : DivisorLaw,
      substantial (H n) C (cell n) ∧ IsConditional (H n) C (cell n) π ∧
      π.usesPrimes (G n) ∧
      ∀ a : ℕ+, π.mass a = (cond (μ n) (E n) {a.val}).toReal := by
    filter_upwards [hH.eventually (cell_divisor_law hD hCD)] with n hn
    exact hn (k n) (hμ n) (hprob n)
  let law (n : ℕ) : DivisorLaw :=
    if h : ∃ π : DivisorLaw, substantial (H n) C (cell n) ∧ IsConditional (H n) C (cell n) π ∧
        π.usesPrimes (G n) ∧
        ∀ a : ℕ+, π.mass a = (cond (μ n) (E n) {a.val}).toReal then
      h.choose
    else (seed n).π₀
  have hlaw : ∀ᶠ n in atTop, substantial (H n) C (cell n) ∧
      IsConditional (H n) C (cell n) (law n) ∧ (law n).usesPrimes (G n) ∧
      ∀ a : ℕ+, (law n).mass a = (cond (μ n) (E n) {a.val}).toReal := by
    filter_upwards [hexlaw] with n hn
    simp only [law, dite_eq_left hn]
    exact hn.choose_spec
  choose cutoff hcutoff using fun n => CodingDensity.cutoff (H n) C
  let s (n : ℕ) := τ * walkLength (H n) C
  let M (n : ℕ) := (seed n).M₀ * Real.exp (2 * ((walkLength (H n) C : ℝ) * logLogHeight (H n)))
  have hpool : ∀ᶠ n in atTop, ∀ p ∈ G n, p.val ≤ H n := by
    filter_upwards [hH.eventually (CodingBins.separatedPrimes C D hD hCD ∅)] with n hn
    exact hn.2.2
  have hdis (n : ℕ) : Disjoint (F n) (G n) := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    exact ((seed n).primes_le p hp).not_gt
      ((le_max_right 1 _).trans_lt ((hcell n).2.1 p hq))
  have hG : ∀ᶠ n in atTop, (∀ p ∈ F n ∪ G n, (p.val : ℝ) ≤ H n) ∧
      CodingVersionsSpec.PoolReadable (H n) C := by
    filter_upwards [hpool, hsmall] with n hp hs
    refine ⟨fun p hp' => (Finset.mem_union.mp hp').elim
      (fun h => ((seed n).primes_le p h).trans hs.2.2.2.2)
      (fun h => Nat.cast_le.mpr (hp p h)), ?_⟩
    exact fun p h => Nat.cast_le.mpr (hp p (Finset.mem_union_left _ h))
  have hsupport : ∀ᶠ n in atTop, ∀ a ∈ (law n).mass.support,
      (t n).val ≤ (a.val : ℝ) ∧
        (a.val : ℝ) ≤ (t n).val * Real.exp (1 / (2 * logLogHeight (H n))) := by
    filter_upwards [hlaw] with n hn
    refine support_of_conditional (p := fun a =>
      (t n).val ≤ (a : ℝ) ∧ (a : ℝ) ≤ (t n).val * Real.exp (1 / (2 * logLogHeight (H n))))
      hn.2.2.2 ((hcell n).2.2.2.2.2.2.2.2.mono fun _ ha => ⟨ha.1, ha.2.1⟩)
  have hmean : Tendsto (fun n => CodingDecodeSpec.dilatedMean (O' n) (H n) C (w n) (ξ n) (s n)
        (law n) (weight (seed n).π₀ (seed n).wIn)) atTop (𝓝 0) := by
    refine hfixed.congr' ?_
    filter_upwards [hlaw] with n hn
    exact CodingDecode.cellMean (O' n) (seed n).π₀ (law n) (seed n).wIn (H n) C τ (k n) (w n) (ξ n) hn.2.2.2
  let err (n : ℕ) := CodingDecodeSpec.weightedError (O' n) (H n) (N n)
    C (w n) (ξ n) (s n) (t n) (fun z => weight (seed n).π₀ (seed n).wIn z * weight (law n) (cutoff n) z)
  have herr : Tendsto err atTop (𝓝 0) := by
    apply CodingDecode.diagonal Q O' H C τ w ξ t F G (fun n => (seed n).π₀) law (fun n => (seed n).wIn) cutoff hH _ hmean
    filter_upwards [hG, hlaw, hsupport] with n hgn hln hsn
    exact ⟨ht n, (hwξ n).2, hgn.2, (seed n).divisor_primes, hln.2.2.1, hdis n, hgn.1, hsn⟩
  let mass (n : ℕ) := (∫ z, (seed n).wIn.toFun z ∂ProfiniteInt.haar) *
    (∫ z, (cutoff n).toFun z ∂ProfiniteInt.haar)
  have hmass : Tendsto mass atTop (𝓝 1) := by
    have hm := cutoffMass_tendsto hη (fun n => (seed n).cutoff_mass)
      (fun n => (CodingBounds.integral_weight (seed n).π₀ (seed n).wIn).2)
    have hc := (CodingDensity.cutoffLimit C D hD hCD).comp hH
    simpa using hm.mul (hc.congr fun n => by rw [hcutoff n]; rfl)
  have hprimes (bound : ℕ) : ∀ᶠ n in atTop, primesAbove (F n ∪ G n) bound := by
    let smallNat := (Finset.range (bound + 1)).filter Nat.Prime
    let small := smallNat.attach.map
      (⟨fun p => (⟨p.val, (Finset.mem_filter.mp p.property).2⟩ : Nat.Primes),
        fun x y h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩ : (↥smallNat) ↪ Nat.Primes)
    filter_upwards [hseedPrime bound, hH.eventually (CodingBins.separatedPrimes C D hD hCD small)]
      with n hn hn'
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hn p hp
    · by_contra! h
      apply Finset.disjoint_left.mp hn'.2.1 hp
      exact Finset.mem_map.mpr
        ⟨⟨p.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h), p.property⟩⟩,
          Finset.mem_attach _ _, Subtype.ext rfl⟩
  let hac (n : ℕ) := CodingModel.prefix_absolutelyContinuous (Q n).toPrefixData (t n)
  let ent (n : ℕ) :=
    @ApEntropyDefsSpec.conditionalEntropyReal _ Ω (Q n).toPrefixData.completedSpace
      (CodingInvariantSpec.completedPrefix (Q n).toPrefixData (t n) (hac n))
      ((Q n).toPrefixData.lowPrimeInformation (N n))
      (CodingReportSpec.message (O' n) (H n) (N n) C (w n) (s n))
  have hreport : ∀ᶠ n in atTop,
      Measurable[(Q n).toPrefixData.completedSpace]
        (CodingReportSpec.message (O' n) (H n) (N n) C (w n) (s n)) ∧
      ent n ≤ (3 * (N n : ℝ) + 1) * Real.log (2 + ((Set.range O.V).ncard : ℝ)) *
        Real.exp (-6 * ((walkLength (H n) C : ℝ) * logLogHeight (H n))) := by
    filter_upwards [hpool, htail] with n hpn htn
    obtain ⟨_, hmsg, hent⟩ := CodingReport.report (O' n) (H n) (N n) C (w n) (s n) (t n) (hac n)
      (fun p hp => (hpn p (Finset.mem_union_left _ hp)).trans (hHN n))
    rw [(hQ n).2.1] at hent
    refine ⟨hmsg, hent.trans ?_⟩
    have hlog : 0 ≤ Real.log (2 + ((Set.range O.V).ncard : ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Set.range O.V).ncard])
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hlog)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htn
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_assoc] using hreal
  have hsaving := hsave H k (fun n => (seed n).M₀) ent (Set.range O.V).ncard hH
    (fun n => (seed n).M₀_ge_one) hM₀
    (Eventually.of_forall fun n => (hcell n).2.2.2.2.2.2.2.1) (hreport.mono fun _ h => h.2)
  apply code_of_eventual_blocks hκ hN herr hmass hprimes
  filter_upwards [hsmall, hG, hsupport, hlaw, hreport, hsaving,
    CodingDensity.weightedBound_along hD hCD hH hM₀] with n hn hp ha hl hm he hb
  obtain ⟨prod, hprod, huse, hweight, hprodMass⟩ := CodingBounds.product
    (seed n).π₀ (law n) (seed n).wIn (cutoff n) (seed n).divisor_primes hl.2.2.1 (hdis n)
  have hNpos : 0 < N n := (Nat.cast_pos.mp hn.1).trans_le (hHN n)
  let N' : ℕ+ := ⟨N n, hNpos⟩
  obtain ⟨hA, hsize⟩ := restored_size hn.1 hn.2.1 hn.2.2.1 (seed n).T₀.property (ht n)
    hn.2.2.2.1 (hceil n) (hcell n).2.2.2.2.2.2.2.1
  obtain ⟨hMB, hMB', hbound⟩ := hb (cell n) hl.1 (law n) hl.2.1 (cutoff n) (hcutoff n)
    (N n) (seed n).M₀_ge_one (hHN n) (weight (seed n).π₀ (seed n).wIn)
    (fun z => (seed n).weight_bounds z)
  rw [(CodingBounds.integral_weight prod (CodingBoundsSpec.productCutoff (seed n).wIn (cutoff n))).1,
    (CodingBounds.integral_weight (seed n).π₀ (seed n).wIn).1,
    (CodingBounds.integral_weight (law n) (cutoff n)).1] at hprodMass
  simp only [mul_assoc] at hMB hMB' hbound
  obtain ⟨hdec, hmeas, _⟩ := CodingDecode.decode (O' n) (H n) (N n) C (w n) (ξ n) (s n) (t n)
    (hwξ n).2 (hHN n) hp.2 (hceil n)
  let B := restoreBlock (hQ n).1 (H n) N' C (w n) (ξ n) (s n) (t n)
    (seed n).π₀ (law n) prod (seed n).wIn (cutoff n) (M n) hprod huse hweight
    (seed n).T₀_ge_one (ht n) (fun e h => (seed n).support_range e h) ha hA hsize
    (fun p h => (Nat.cast_le.mp (hp.1 p h)).trans (hHN n)) hMB hMB'
    (fun z => (hbound z).2) hm.1 ⟨hdec, hmeas⟩
  refine ⟨N', B.val, rfl, rfl, B.property.2.1.trans hprodMass, B.property.2.2.1 O (hQ n).2.2.2, ?_⟩
  unfold CodingCodeSpec.entropySaving
  rw [B.property.2.2.2 (hac n)]
  exact he

end
end OrdinaryV89.CodingWeighted
