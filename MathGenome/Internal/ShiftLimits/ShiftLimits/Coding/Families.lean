import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Families
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMessage
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingFamilySampling
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory OrdinaryV89

namespace ShiftLimits.Coding.Families

open CodingTableSpec CodingModelSpec CodingTestsSpec

universe u v

theorem tableLaws : FamiliesSpec.TableLaws := by
  refine ⟨CodingTable.memExponentRange, CodingTable.exponentRangesEventuallyNonempty,
    CodingTable.subsetChoicesNonempty, CodingTable.subsetSpecification, CodingTable.scaleAtLast,
    CodingTable.tableMassNonnegative, CodingTable.exponentLawNormalized,
    CodingTable.subsetLawNormalized, CodingTable.tableLawEventuallyNormalized,
    CodingTable.levelMassNonnegative, ?_⟩
  intro κ hκ hκ₁
  have hf := CodingFamilies.nonempty κ hκ hκ₁ 64 ⟨⟨6, by decide⟩, le_rfl⟩
  filter_upwards [hf] with N hn a j
  apply CodingTable.levelLawNormalized κ N a j
  · by_cases hj : j.val = 0
    · simpa only [D, hj, ite_true, CodingFamiliesSpec.primes] using hn.2 a (.inl j)
    · exact hn.2 a (.inr (.inl ⟨j, hj⟩))
  · exact fun i => hn.2 a (.inl i.val)

theorem longSampleLaw : FamiliesSpec.LongSampleLaw.{u} := by
  intro κ hκ hκ₁
  filter_upwards [CodingTable.tableLawEventuallyNormalized κ hκ hκ₁] with N hN
  intro Ω mΩ P T
  have hpos (a : Table κ N) : 0 < (scale a : ℝ) * T.val :=
    (CodingBackgroundSpec.longCutoff a T).property
  refine ⟨CodingTable.jointLawNormalized κ N _ _ hN ?_, ?_⟩
  · intro a
    rw [dite_eq_left (hpos a)]
    exact (P.probability _).measure_univ
  · intro a S hS
    rw [CodingTable.jointLawSlice κ N _ _ a S hS, dite_eq_left (hpos a)]
    rfl

theorem familyBounds : FamiliesSpec.FamilyBounds :=
  ⟨CodingFamilies.nonempty, CodingFamilies.logScale, CodingFamilies.separation,
    CodingFamilies.steps, CodingFamilies.firstStepCount, CodingFamilies.coefficients,
    CodingFamilies.familyCoefficients⟩

theorem initialMessage : FamiliesSpec.InitialMessage.{u} :=
  ⟨CodingMessage.conditionalPhases, CodingMessage.positionsKnown, CodingMessage.rowsReported,
    CodingMessage.messageMemAlphabet, CodingMessage.alphabetLogBound⟩

theorem samplingBounds : FamiliesSpec.SamplingBounds.{u,v} :=
  ⟨CodingFamilySampling.coprime, CodingFamilySampling.sampling, CodingFamilySampling.pairedSampling,
    CodingFamilySampling.rateTendsToZero⟩

open CodingCodeSpec CodingDescentSpec CodingFamilySamplingSpec CodingSampleSpec

open private entropy_pullback rowMessage_nullMeasurable rowDecoder offset_measurable
  measurePreserving_uncomplete from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSample

open private background_le_completion from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDescent

open private eventual_parameters supports_large family_weight_hypotheses hits_eq_haarHits
  sampling_bound from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingFamilySampling

set_option linter.style.haveILetI false in
private theorem sampleDecodedRow {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {X : Type v} [mX : MeasurableSpace X] {P : PrefixModel Ω} {N : ℕ+}
    (data : Block P N) (O : CodingObservableSpec.Observable P) (p s : ℕ+)
    (c : ℝ) (hc : 1 ≤ c) (hps : p.val ≤ s.val) (hsc : (s.val : ℝ) ≤ c * p.val)
    (havoid : ∀ q ∈ data.primes, ¬ q.val ∣ s.val)
    (F : Finset Nat.Primes) (hF : Eligible N s F)
    (ν : Measure X) [IsProbabilityMeasure ν] (y : X → Ω)
    (hy : CorrectMarginal data p ν y)
    (d : ℝ) (w : Fin N.val → Ω → (F → Bool) → ℝ)
    (hw : WeightHypotheses data p s F d w) :
    (∫ x, |((s.val : ℝ) / (N.val * p.val : ℝ)) *
      ∑ i : Fin N.val, envelope data p s i (y x) *
        (w i (y x) (hits P s F i (y x)) - 1) *
        (if hi : offset P s i (y x) < N.val * p.val then
           rowWord data O p s (y x) ⟨offset P s i (y x), hi⟩
         else 0)| ∂ν) ≤
      32 * c * Real.sqrt (data.M * d * (2 * c * messageEntropy data + 1) / N.val) := by
  let t := scaleCutoff p data.T
  let μ := P.M t
  let mc : MeasurableSpace Ω := inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))
  let G := @background Ω mΩ P N s
  letI : MeasurableSpace Ω := mΩ
  let μc : @Measure Ω mc := sampleMeasure data p
  have hμc : @IsProbabilityMeasure Ω mc μc :=
    ⟨(Measure.completion_apply μ Set.univ).trans (P.probability t).measure_univ⟩
  have hG : G ≤ mc := background_le_completion P N s _
  let msg := rowMessage data s
  have hm : @Measurable Ω _ mc _ msg := rowMessage_nullMeasurable data p s hps
  have ht : ApEntropyDefsSpec.conditionalEntropyReal ν (G.comap y) (msg ∘ y) ≤
      2 * c * messageEntropy data := calc
    _ = @ApEntropyDefsSpec.conditionalEntropyReal _ Ω mc μc G msg :=
      @entropy_pullback X Ω _ mX mc _ _ _ ν _ μc hμc y hy G hG msg hm
    _ ≤ c * messageEntropy data := CodingDescent.entropy data p s c hps hsc
    _ ≤ _ := by
      have hnonneg : 0 ≤ c * messageEntropy data :=
        mul_nonneg (zero_le_one.trans hc) ENNReal.toReal_nonneg
      linarith
  obtain ⟨decode, hdecode, hbound, hagree⟩ := rowDecoder data O p s hps
  let atPosition (v : Fin data.alphabetSize) (k : ℕ) (x : Ω) :=
    if hk : k < N.val * p.val then decode ⟨k, hk⟩ v x else 0
  let word (i : Fin N.val) (v : Fin data.alphabetSize) (x : Ω) :=
    atPosition v (offset P s i x) x
  have hword (i v) : Measurable[G] (word i v) := by
    have hpos (k : ℕ) : Measurable[G] (atPosition v k) := by
      by_cases hk : k < N.val * p.val
      · simpa only [atPosition, dite_eq_left hk] using hdecode ⟨k, hk⟩ v
      · simp [atPosition, hk, measurable_const]
    have hprod : @Measurable (ℕ × Ω) ℝ (MeasurableSpace.prod inferInstance G) _
        (fun z => atPosition v z.1 z.2) :=
      @measurable_from_prod_countable_right _ _ _ _ G _ _ _ _ hpos
    exact hprod.comp ((offset_measurable P s i).prodMk (measurable_id'' le_rfl))
  have hwordBound (i v x) : |word i v x| ≤ 2 := by
    dsimp only [word, atPosition]
    split
    · exact (hbound _ _ _).trans (by norm_num)
    · norm_num
  have hym : Measurable[mX, mc] y := by
    obtain ⟨hmeas, _⟩ := hy
    exact hmeas
  have hresult := CodingSample.sampling data p s c F hF hps hsc havoid ν y hy d w hw
    (msg ∘ y) (hm.comp hym) word hword hwordBound _ ht
  have hproj : MeasurePreserving y ν μ := (measurePreserving_uncomplete μ).comp hy
  refine (le_of_eq ?_).trans hresult
  apply integral_congr_ae
  filter_upwards [hproj.quasiMeasurePreserving.ae hagree] with x hx
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : offset P s i (y x) < N.val * p.val
  · simp only [word, atPosition, dite_eq_left hi, Function.comp_apply, msg, hx]
  · simp [word, atPosition, hi]

theorem decodedRowSampling : FamiliesSpec.DecodedRowSampling.{u,v} := by
  intro κ hκ hκ₁ B hB E hE
  obtain ⟨c, A, hc, hA, parameters⟩ := eventual_parameters κ hκ hκ₁ B hB E hE
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  refine ⟨32 * c * ((1 + A) * Real.sqrt (2 * c)), by positivity, ?_⟩
  intro Ω mΩ P length O data hdata
  have hpar := hdata.2.2.1.1.eventually parameters
  have hcop := CodingFamilySampling.coprime κ B hB E hE O data hdata
  filter_upwards [hpar, hcop] with j hj hcop
  intro a s hs f g hfg hstep X mX ν hν y hy
  obtain ⟨hL, hfamilies⟩ := hj
  obtain ⟨hn, hd, hl, hm, hrow⟩ := hfamilies a
  obtain ⟨hs₁, hs₂⟩ := hrow s hs
  have hs₂' : (s.val : ℝ) ≤ c * (rowScale a).val := by exact_mod_cast hs₂
  have he : Eligible (length j) s (supports B a f g) :=
    fun q hq => ⟨supports_large f g hl q hq, hstep q hq⟩
  have havoid (q : Nat.Primes) (hq : q ∈ (data j).primes) : ¬q.val ∣ s.val :=
    q.property.coprime_iff_not_dvd.mp (hcop a s hs q hq)
  let b := 1 + A * (Real.log (length j).val ^ 5 * ((length j).val : ℝ) ^ gamma κ)
  have hb : 1 ≤ b := le_add_of_nonneg_right
    (mul_nonneg hA.le (mul_nonneg (pow_nonneg (zero_le_one.trans hL) _)
      (Real.rpow_nonneg (by positivity) _)))
  obtain ⟨w, hw, heq⟩ := family_weight_hypotheses (data j) (rowScale a) s f g hfg hn hd hb
    (fun f q hq => by simpa only [b, add_sub_cancel_left] using hm f q hq)
  have hsample := sampleDecodedRow (data j) O (rowScale a) s c hc' hs₁ hs₂'
    havoid (supports B a f g) he ν y hy (b ^ 2) (fun _ _ => w) hw
  simp_rw [hits_eq_haarHits, heq] at hsample
  exact hsample.trans (sampling_bound (data j) hκ hc' hA hL (hdata.2.2.2.1 j))

end ShiftLimits.Coding.Families
