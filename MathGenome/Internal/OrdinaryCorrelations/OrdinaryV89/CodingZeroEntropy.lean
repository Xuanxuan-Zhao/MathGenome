import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingZeroEntropy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingObservable
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy
import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory
open scoped Topology ENNReal

namespace OrdinaryV89.CodingZeroEntropy

open CodingModelSpec CodingObservableSpec CodingSeedSpec

private theorem conditionalEntropyReal_le_letterEntropyReal
    {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} (hG : G ≤ m) {A : Ω → α} (hA : Measurable[m] A) :
    @ApEntropyDefsSpec.conditionalEntropyReal α Ω m μ G A ≤ @ApEntropyDefsSpec.letterEntropyReal α Ω m μ A := by
  let : MeasurableSpace Ω := m
  have hbot : @ApEntropyDefsSpec.conditionalEntropy α Ω m μ ⊥ A = letterEntropy μ A := by
    classical
    have hl (x : Ω) (a : α) : @ApEntropyDefsSpec.conditionalLaw α Ω m μ ⊥ A x a = letterLaw μ A a := by
      have hs : MeasurableSet (A ⁻¹' {a}) := hA (measurableSet_singleton a)
      simp [ApEntropyDefsSpec.conditionalLaw, condLExp_bot, lintegral_indicator hs,
        ApEntropyDefsSpec.letterLaw]
    have he (x : Ω) : @ApEntropyDefsSpec.conditionalLaw α Ω m μ ⊥ A x =
        ApEntropyDefsSpec.letterLaw μ A := funext (hl x)
    simp only [ApEntropyDefsSpec.conditionalEntropy, he, lintegral_const, measure_univ, mul_one,
      ApEntropyDefsSpec.letterEntropy]
  have hfinite : letterEntropy μ A ≠ ⊤ := by
    rw [← hbot]
    exact conditionalEntropy_ne_top_of_finite μ ⊥ A
  exact ENNReal.toReal_mono hfinite
    ((ApEntropy.conditioningDecreases μ (bot_le : ⊥ ≤ G) hG hA).trans_eq hbot)

private theorem fullWordSeed {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    (hbudget : (Specs.wordEntropy O n + 1) / (n : ℝ) ≤ η) :
    ∃ s : Seed O η, s.n = n ∧ s.primes = ∅ ∧ s.T₀ = Specs.unitCutoff ∧
        s.π₀.mass = Finsupp.single 1 1 ∧ s.M₀ = 1 ∧
        (∀ z, s.wIn.toFun z = 1 ∧ s.rho z = 1) ∧
        s.Y = word O s.n ∧
        (∃ decode : Fin s.alphabetSize → Fin s.n → ℝ,
          ∀ x, decode (s.message x) = word O s.n x) ∧
        weightedError O s.T₀ s.rho s.Y = 0 ∧ s.K₀ ≤ Specs.wordEntropy O s.n := by
  classical
  obtain ⟨hWnull, hfinite, hbound⟩ := CodingObservable.word_properties O n
  let W := word O n
  let : Fintype (Set.range W) := hfinite.fintype
  let e := Fintype.equivFin (Set.range W)
  let C := e ∘ Set.rangeFactorization W
  let decode := fun k => (e.symm k).val
  have hdecode (x : Ω) : decode (C x) = W x := by simp [C, decode]
  have hW : Measurable[P.toPrefixData.completedSpace] W := hWnull.measurable'
  have hC : Measurable[P.toPrefixData.completedSpace] C :=
    (Measurable.of_discrete : Measurable e).comp hW.subtype_mk
  have hread : P.toPrefixData.Readable P.toPrefixData.completedSpace C :=
    hC.eventuallyMeasurable
  have hdecodeRead : P.toPrefixData.Readable (decoderInformation P.toPrefixData 1 C) W := by
    have hmsg : Measurable[decoderInformation P.toPrefixData 1 C] C :=
      measurable_iff_comap_le.mpr le_sup_right
    have h : Measurable[decoderInformation P.toPrefixData 1 C] (decode ∘ C) :=
      (Measurable.of_discrete : Measurable decode).comp hmsg
    exact Eq.mp (congrArg (P.toPrefixData.Readable (decoderInformation P.toPrefixData 1 C))
      (funext hdecode : decode ∘ C = W)) h.eventuallyMeasurable
  let μ := completedPrefix P.toPrefixData Specs.unitCutoff
  let : IsProbabilityMeasure μ :=
    CodingSeed.completedPrefix_probability P.toPrefixData Specs.unitCutoff
  have hmass (a : Set.range W) :
      @letterLaw _ _ P.toPrefixData.completedSpace μ C (e a) =
        letterLaw (P.M Specs.unitCutoff) W a.val := by
    have he : C ⁻¹' {e a} = W ⁻¹' {a.val} := by
      ext x
      simp [C, Set.rangeFactorization, Subtype.ext_iff]
    simp only [ApEntropyDefsSpec.letterLaw, he]
    rw [CodingSeed.completedPrefix_apply P.toPrefixData Specs.unitCutoff
      (hW (measurableSet_singleton a.val))]
  have hentropy :
      @letterEntropyReal _ _ P.toPrefixData.completedSpace μ C = Specs.wordEntropy O n := by
    refine congrArg ENNReal.toReal ?_
    change (∑' k, ENNReal.ofReal
        (Real.negMulLog (@ApEntropyDefsSpec.letterLaw _ _ P.toPrefixData.completedSpace μ C k))) =
      ∑' a, ENNReal.ofReal (Real.negMulLog (letterLaw (P.M Specs.unitCutoff) W a))
    rw [← e.tsum_eq,
      tsum_congr (fun a => congrArg (fun r => ENNReal.ofReal (Real.negMulLog r)) (hmass a)),
      tsum_subtype (Set.range W) (fun a => ENNReal.ofReal
        (Real.negMulLog (letterLaw (P.M Specs.unitCutoff) W a)))]
    apply tsum_congr
    intro a
    by_cases ha : a ∈ Set.range W
    · exact Set.indicator_of_mem ha _
    · have he : W ⁻¹' {a} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun hx => ha ⟨x, hx⟩
      simp [Set.indicator_of_notMem ha, ApEntropyDefsSpec.letterLaw, he]
  have hK : messageEntropy P.toPrefixData Specs.unitCutoff 1 C ≤ Specs.wordEntropy O n :=
    (@conditionalEntropyReal_le_letterEntropyReal Ω _ P.toPrefixData.completedSpace
      _ _ _ μ _ _ (CodingModel.information_le_completed P.toPrefixData 1) C hC).trans_eq hentropy
  obtain ⟨_, π, w, hπ, hprimes, hw, hweight⟩ := CodingWeight.empty_primes
  have herr : weightedError O Specs.unitCutoff (CodingWeightSpec.weight π w) W = 0 := by
    simp [weightedError, PrefixData.expectation, W]
  let s : Seed O η :=
    { eta_pos := hη
      T₀ := Specs.unitCutoff
      T₀_ge_one := le_rfl
      π₀ := π
      support_range := by
        intro a ha
        have ha' : a = 1 := by simpa [hπ] using ha
        subst a
        norm_num [Specs.unitCutoff]
      primes := ∅
      divisor_primes := hprimes
      F₀ := 1
      primes_le := by simp
      wIn := w
      cutoff_mass := by
        let : IsProbabilityMeasure ProfiniteInt.haar := ProfiniteInt.haar_probability
        simp only [hw, integral_const, probReal_univ, smul_eq_mul, one_mul]
        linarith
      M₀ := 1
      M₀_ge_one := le_rfl
      weight_bounds := by simp [hweight]
      n := n
      n_pos := hn
      alphabetSize := Fintype.card (Set.range W)
      message := C
      message_readable := hread
      Y := W
      decoder_readable := hdecodeRead
      word_bound := hbound
      error_le := herr.trans_le hη.le
      entropy_le := by
        rw [one_mul]
        exact (div_le_div_of_nonneg_right (add_le_add hK (le_refl (1 : ℝ)))
          (Nat.cast_nonneg n)).trans hbudget }
  exact ⟨s, rfl, rfl, rfl, hπ, rfl, fun z => ⟨hw z, hweight z⟩,
    rfl, ⟨decode, hdecode⟩, herr, hK⟩

theorem fullWordSeeds : Specs.FullWordSeeds := by
  intro Ω _ P O h
  let η (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hη (j : ℕ) : 0 < η j := by dsimp [η]; positivity
  have hanti : Antitone η := by
    intro j k hjk
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hjk)
  have hlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : Tendsto (fun n : ℕ => (Specs.wordEntropy O n + 1) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [← add_div, add_zero] using
      h.add (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0))
  have hs (j : ℕ) : ∃ n : ℕ, 0 < n ∧ (Specs.wordEntropy O n + 1) / (n : ℝ) ≤ η j :=
    (((eventually_gt_atTop 0).and (hb.eventually (eventually_lt_nhds (hη j)))).mono
      fun _ hj => ⟨hj.1, hj.2.le⟩).exists
  choose n hn hbudget using hs
  choose s _ hs using fun j => fullWordSeed O (hn j) (hη j) (hbudget j)
  exact ⟨η, s, hanti, hlim, hs⟩

theorem hasSeeds_of_sublinearEntropy : Specs.HasSeedsOfSublinearEntropy := by
  intro Ω _ P O h
  obtain ⟨η, s, ha, ht, hs⟩ := fullWordSeeds O h
  exact ⟨η, s, ha, ht, fun bound => Eventually.of_forall fun j => by
    rw [(hs j).1]
    simp [CodingWeightSpec.primesAbove]⟩

end OrdinaryV89.CodingZeroEntropy
