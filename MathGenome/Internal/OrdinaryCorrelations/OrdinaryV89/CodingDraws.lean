import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDraws
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidues
import Mathlib.Data.Nat.Squarefree

open MeasureTheory
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingDraws

noncomputable section

open CodingDrawsSpec

abbrev logHeight : CodingDrawsSpec.logHeightType := CodingDrawsSpec.logHeight
abbrev logLogHeight : CodingDrawsSpec.logLogHeightType := CodingDrawsSpec.logLogHeight
abbrev markProbability : CodingDrawsSpec.markProbabilityType := CodingDrawsSpec.markProbability
abbrev walkLength : CodingDrawsSpec.walkLengthType := CodingDrawsSpec.walkLength
abbrev bins : CodingDrawsSpec.binsType := CodingDrawsSpec.bins
abbrev binPrimes : CodingDrawsSpec.binPrimesType := CodingDrawsSpec.binPrimes
abbrev pool : CodingDrawsSpec.poolType := CodingDrawsSpec.pool
abbrev binCount : CodingDrawsSpec.binCountType := CodingDrawsSpec.binCount
abbrev binSize : CodingDrawsSpec.binSizeType := CodingDrawsSpec.binSize
abbrev binLaw : CodingDrawsSpec.binLawType := CodingDrawsSpec.binLaw
abbrev primeLawInBin : CodingDrawsSpec.primeLawInBinType := CodingDrawsSpec.primeLawInBin
abbrev stepLaw : CodingDrawsSpec.stepLawType := CodingDrawsSpec.stepLaw
abbrev stepsLaw : CodingDrawsSpec.stepsLawType := CodingDrawsSpec.stepsLaw
abbrev multiplier : CodingDrawsSpec.multiplierType := @CodingDrawsSpec.multiplier
abbrev multiplierLaw : CodingDrawsSpec.multiplierLawType := CodingDrawsSpec.multiplierLaw
abbrev AdmissibleMultiplier : CodingDrawsSpec.AdmissibleMultiplierType := CodingDrawsSpec.AdmissibleMultiplier
abbrev auxiliaryCount : CodingDrawsSpec.auxiliaryCountType := CodingDrawsSpec.auxiliaryCount
abbrev auxiliaryPrimes : CodingDrawsSpec.auxiliaryPrimesType := CodingDrawsSpec.auxiliaryPrimes
abbrev auxiliaryFactors : CodingDrawsSpec.auxiliaryFactorsType := CodingDrawsSpec.auxiliaryFactors
abbrev auxiliaryNormalizer : CodingDrawsSpec.auxiliaryNormalizerType := CodingDrawsSpec.auxiliaryNormalizer
abbrev auxiliaryLaw : CodingDrawsSpec.auxiliaryLawType := CodingDrawsSpec.auxiliaryLaw
abbrev uniformUnit : CodingDrawsSpec.uniformUnitType := CodingDrawsSpec.uniformUnit
abbrev singleMarkLaw : CodingDrawsSpec.singleMarkLawType := CodingDrawsSpec.singleMarkLaw
abbrev Marks : CodingDrawsSpec.MarksType := CodingDrawsSpec.Marks
abbrev marksLaw : CodingDrawsSpec.marksLawType := CodingDrawsSpec.marksLaw
abbrev jointLaw : CodingDrawsSpec.jointLawType := CodingDrawsSpec.jointLaw
abbrev valuationNat : CodingDrawsSpec.valuationNatType := CodingDrawsSpec.valuationNat
abbrev score : CodingDrawsSpec.scoreType := CodingDrawsSpec.score
abbrev totalValuation : CodingDrawsSpec.totalValuationType := CodingDrawsSpec.totalValuation
abbrev totalValuationAtLeastOne : CodingDrawsSpec.totalValuationAtLeastOneType := CodingDrawsSpec.totalValuationAtLeastOne

private theorem index_le_two_pow_succ (i : ℕ) : i ≤ 2 ^ (i + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    have hp : 0 < (2 : ℕ) ^ (i + 1) := by positivity
    omega

theorem memBins : memBinsStatement := by
  intro H C₀ i
  unfold CodingDrawsSpec.bins
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨And.right, fun h => ⟨Nat.le_floor ?_, h⟩⟩
  have hi : (i : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by exact_mod_cast index_le_two_pow_succ i
  exact hi.trans h.2

set_option backward.isDefEq.respectTransparency false in
theorem memBinPrimes : memBinPrimesStatement := by
  intro i p
  unfold CodingDrawsSpec.binPrimes
  rw [Finset.mem_subtype, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_comm]

set_option backward.isDefEq.respectTransparency false in
theorem memAuxiliaryPrimes : memAuxiliaryPrimesStatement := by
  intro H p
  unfold CodingDrawsSpec.auxiliaryPrimes
  rw [Finset.mem_subtype, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨And.right, fun h => ⟨Nat.le_floor ?_, h⟩⟩
  exact (Real.log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp h.2

private theorem uniformFinset_univ {α : Type*} [MeasurableSpace α]
    (s : Finset α) (hs : s.Nonempty) : Measure.uniformOfFinset s Set.univ = 1 := by
  classical
  rw [Measure.uniformOfFinset, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hs.card_pos.ne') (ENNReal.natCast_ne_top _)

theorem stepLawProbability : stepLawProbabilityStatement := by
  intro H C₀ hbins hprimes
  constructor
  rw [CodingDrawsSpec.stepLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  calc
    _ = ∑ _ ∈ bins H C₀, ((binCount H C₀ : ℝ≥0∞)⁻¹) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [CodingDrawsSpec.primeLawInBin, uniformFinset_univ _ (hprimes i hi), mul_one]
    _ = 1 := by
      simpa [CodingDrawsSpec.binCount, Measure.uniformOfFinset, Measure.finsetSum_apply,
        Measure.smul_apply] using uniformFinset_univ (bins H C₀) hbins

private theorem measurable_multiplier (j : ℕ) : Measurable (multiplier (j := j)) :=
  measurable_of_countable _

theorem multiplierLawProbability : multiplierLawProbabilityStatement := by
  intro H C₀ j hbins hprimes
  let : IsProbabilityMeasure (stepLaw H C₀) := stepLawProbability H C₀ hbins hprimes
  exact (Measure.isProbabilityMeasure_map_iff (measurable_multiplier j).aemeasurable).2
    (inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin j => stepLaw H C₀)))

theorem multiplierLawZero : multiplierLawZeroStatement := by
  intro H C₀
  rw [CodingDrawsSpec.multiplierLaw, CodingDrawsSpec.stepsLaw, Measure.pi_of_empty,
    Measure.map_dirac' (measurable_multiplier 0)]
  simp [CodingDrawsSpec.multiplier]

private theorem auxiliaryFactor_pos {H d : ℕ} (hd : d ∈ auxiliaryFactors H) : 0 < d := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hd
  exact Finset.prod_pos fun p _ => p.property.pos

theorem auxiliaryLawProbability : auxiliaryLawProbabilityStatement := by
  intro H hs
  constructor
  rw [CodingDrawsSpec.auxiliaryLaw, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  apply ENNReal.inv_mul_cancel
  · obtain ⟨d, hd⟩ := hs
    apply ne_of_gt
    change 0 < ∑ n ∈ auxiliaryFactors H, (n : ℝ≥0∞)⁻¹
    exact (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top d)).trans_le
      (Finset.single_le_sum (f := fun n : ℕ => (n : ℝ≥0∞)⁻¹) (fun _ _ => bot_le) hd)
  · exact ENNReal.sum_ne_top.mpr fun d hd =>
      ENNReal.inv_ne_top.mpr (by exact_mod_cast (auxiliaryFactor_pos hd).ne')

theorem auxiliaryLawSingleton : auxiliaryLawSingletonStatement := by
  classical
  intro H d
  rw [CodingDrawsSpec.auxiliaryLaw, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton d)]
  by_cases hd : d ∈ auxiliaryFactors H
  · simp only [hd, ite_true]
    rw [Finset.sum_eq_single_of_mem d hd]
    · simp
    · intro e _ he
      simp [he]
  · simp only [hd, ite_false]
    rw [Finset.sum_eq_zero]
    · simp
    · intro e he
      have hne : e ≠ d := fun h => hd (h ▸ he)
      simp [hne]

private theorem uniformUnit_univ : uniformUnit Set.univ = 1 := by
  simp [CodingDrawsSpec.uniformUnit, Real.volume_Ioo]

theorem singleMarkLawProbability : singleMarkLawProbabilityStatement := by
  intro H D₀ hθ
  constructor
  simp only [CodingDrawsSpec.singleMarkLaw, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), uniformUnit_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hθ.2) hθ.1, sub_add_cancel, ENNReal.ofReal_one]

theorem singleMarkLawZero : singleMarkLawZeroStatement := by
  intro H D₀
  have hz : uniformUnit {0} = 0 := by
    change volume.restrict (Set.Ioo (0 : ℝ) 1) {0} = 0
    rw [Measure.restrict_apply (measurableSet_singleton 0)]
    simp
  simp [CodingDrawsSpec.singleMarkLaw, hz]

theorem singleMarkLawPositive : singleMarkLawPositiveStatement := by
  intro H D₀
  have hunit : uniformUnit (Set.Ioo 0 1) = 1 := by
    simp [CodingDrawsSpec.uniformUnit, Measure.restrict_apply measurableSet_Ioo, Real.volume_Ioo]
  simp [CodingDrawsSpec.singleMarkLaw, hunit, Measure.dirac_apply' _ measurableSet_Ioo]

theorem valuationNatCorrect : valuationNatCorrectStatement := by
  intro p z hz
  have hz' : (z p : ℚ_[p.val]) ≠ 0 := by simpa using hz
  rw [LocalUniformity.Compatible.valuation, Padic.addValuation.apply hz',
    PadicInt.valuation_coe]
  rfl

theorem translatedCoordinatesNonzero : translatedCoordinatesNonzeroStatement := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro p
  let μ (q : Nat.Primes) : Measure (PrimeIntegers q) := LocalUniformity.Compatible.haar q.val
  let (q : Nat.Primes) : IsProbabilityMeasure (μ q) :=
    LocalUniformity.Compatible.Results.haarProbability q.val
  have hp := measurePreserving_eval_infinitePi μ p
  have h : ∀ᵐ z ∂ProfiniteInt.haar, z p ≠ -(i : PrimeIntegers p) := by
    change ∀ᵐ z ∂Measure.infinitePi μ, Function.eval p z ≠ -(i : PrimeIntegers p)
    have hs : MeasurableSet {a : PrimeIntegers p | a ≠ -(i : PrimeIntegers p)} :=
      (measurableSet_singleton _).compl
    apply (ae_map_iff hp.measurable.aemeasurable hs).mp
    rw [hp.map_eq]
    exact (μ p).ae_ne _
  filter_upwards [h] with z hz
  change z p + (i : PrimeIntegers p) ≠ 0
  simpa only [ne_eq, add_eq_zero_iff_eq_neg] using hz

theorem markProbability_mem_Icc {H : ℕ} {D₀ : ℝ}
    (hH : 1 ≤ logHeight H) (hD : 1 < D₀) : markProbability H D₀ ∈ Set.Icc 0 1 :=
  ⟨Real.rpow_nonneg (zero_le_one.trans hH) _,
    Real.rpow_le_one_of_one_le_of_nonpos hH (neg_nonpos.mpr (zero_le_one.trans hD.le))⟩

theorem jointLawProbability {H : ℕ} {C₀ D₀ : ℝ} {j : ℕ}
    (hb : (bins H C₀).Nonempty) (hp : ∀ i ∈ bins H C₀, (binPrimes i).Nonempty)
    (hd : (auxiliaryFactors H).Nonempty) (hw : markProbability H D₀ ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (jointLaw H C₀ D₀ j) := by
  let : IsProbabilityMeasure (multiplierLaw H C₀ j) := multiplierLawProbability H C₀ j hb hp
  let : IsProbabilityMeasure (auxiliaryLaw H) := auxiliaryLawProbability H hd
  let : IsProbabilityMeasure (singleMarkLaw H D₀) := singleMarkLawProbability H D₀ hw
  unfold jointLaw CodingDrawsSpec.jointLaw CodingDrawsSpec.marksLaw
  infer_instance

private theorem measurableSet_valuationNat_ge (p : Nat.Primes) (n : ℕ) :
    MeasurableSet {z : ProfiniteInt | n ≤ valuationNat p z} := by
  cases n with
  | zero => simp
  | succ k =>
    let r := LocalUniformity.Compatible.residue p.val (k + 1)
    have hr : Continuous fun z : ProfiniteInt => r (z p) :=
      (LocalUniformity.Compatible.Results.residue_continuous p.val (k + 1)).comp
        (continuous_apply p)
    have hz : MeasurableSet {z : ProfiniteInt | z p ≠ 0} :=
      (isClosed_singleton.preimage (continuous_apply p)).measurableSet.compl
    suffices {z : ProfiniteInt | k + 1 ≤ valuationNat p z} =
        {z | z p ≠ 0} ∩ {z | r (z p) = 0} by
      rw [this]
      exact hz.inter (isClosed_singleton.preimage hr).measurableSet
    ext z
    change k + 1 ≤ valuationNat p z ↔ z p ≠ 0 ∧ r (z p) = 0
    by_cases h : z p = 0
    · simp [h, CodingDrawsSpec.valuationNat]
    · rw [← LocalUniformity.Compatible.Results.valuationResidue p.val (z p) (k + 1),
        valuationNatCorrect p z h, and_iff_right h]
      norm_cast

theorem measurable_valuationNat (p : Nat.Primes) : Measurable (valuationNat p) := by
  apply measurable_to_countable'
  intro n
  have heq : {z | valuationNat p z = n} =
      {z | n ≤ valuationNat p z} \ {z | n + 1 ≤ valuationNat p z} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    omega
  change MeasurableSet {z | valuationNat p z = n}
  rw [heq]
  exact (measurableSet_valuationNat_ge p n).diff (measurableSet_valuationNat_ge p (n + 1))

theorem measurable_score (H : ℕ) (C₀ : ℝ) :
    Measurable (fun x : Marks H C₀ × ProfiniteInt => score H C₀ x.1 x.2) := by
  unfold score CodingDrawsSpec.score
  apply Finset.measurable_sum
  intro p _
  have hdiv : MeasurableSet {z | ProfiniteInt.Divides p.val.val z} :=
    (ProfiniteInt.isClopen_residue_fiber p.val.val 0).1.measurableSet
  have hw : Measurable (fun x : Marks H C₀ × ProfiniteInt => x.1 p) :=
    (measurable_pi_apply p).comp measurable_fst
  have hv : Measurable (fun x : Marks H C₀ × ProfiniteInt =>
      ((valuationNat p.val x.2 - 1 : ℕ) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => ((n - 1 : ℕ) : ℝ))).comp
      ((measurable_valuationNat p.val).comp measurable_snd)
  exact (hw.piecewise (hdiv.preimage measurable_snd) measurable_const).add hv

theorem measurable_totalValuation (H : ℕ) (C₀ : ℝ) :
    Measurable (totalValuation H C₀) := by
  unfold totalValuation CodingDrawsSpec.totalValuation
  exact Finset.measurable_sum _ fun p _ => measurable_valuationNat p.val

theorem measurable_totalValuationAtLeastOne (H : ℕ) (C₀ : ℝ) :
    Measurable (totalValuationAtLeastOne H C₀) :=
  (measurable_of_countable (fun n : ℕ => max 1 n)).comp (measurable_totalValuation H C₀)

/-- The embedding of prime indices into the natural numbers. -/
def primeValue : Nat.Primes ↪ ℕ := ⟨fun p => p.val, Subtype.val_injective⟩

set_option backward.isDefEq.respectTransparency false in
theorem memAuxiliaryFactors (H d : ℕ) :
    d ∈ auxiliaryFactors H ↔ Squarefree d ∧ d.primeFactors.card = auxiliaryCount H ∧
      d.primeFactors ⊆ (auxiliaryPrimes H).map primeValue := by
  classical
  change d ∈ ((auxiliaryPrimes H).powersetCard (auxiliaryCount H)).image
      (fun s => ∏ p ∈ s, p.val) ↔ _
  constructor
  · intro hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    have hprime : ∀ n ∈ s.map primeValue, n.Prime := by
      intro n hn
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hn
      exact p.property
    have hf : (∏ p ∈ s, p.val).primeFactors = s.map primeValue := by
      change (∏ p ∈ s, primeValue p).primeFactors = _
      simpa only [Finset.prod_map] using Nat.primeFactors_prod hprime
    refine ⟨?_, ?_⟩
    · apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro p _ q _ hpq
        change IsRelPrime p.val q.val
        have hc := (Nat.coprime_primes p.property q.property).mpr
          (fun h => hpq (Subtype.ext h))
        intro n hnp hnq
        exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd hnp hnq))
      · exact fun p _ => p.property.squarefree
    · rw [hf, Finset.card_map]
      exact ⟨hcard, Finset.map_subset_map.mpr hsub⟩
  · rintro ⟨hsq, hcard, hsub⟩
    let s : Finset Nat.Primes := d.primeFactors.subtype Nat.Prime
    have hs : s.map primeValue = d.primeFactors := by
      ext n
      constructor
      · intro hn
        obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hn
        exact Finset.mem_subtype.mp hp
      · intro hn
        exact Finset.mem_map.mpr ⟨⟨n, Nat.prime_of_mem_primeFactors hn⟩,
          Finset.mem_subtype.mpr hn, rfl⟩
    refine Finset.mem_image.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.map_subset_map.mp (hs.symm ▸ hsub)
    · rw [← Finset.card_map primeValue, hs, hcard]
    · change (∏ p ∈ s, id (primeValue p)) = d
      rw [← Finset.prod_map s primeValue id, hs]
      exact Nat.prod_primeFactors_of_squarefree hsq

private theorem stepLaw_ae_mem_pool (H : ℕ) (C₀ : ℝ) :
    ∀ᵐ p ∂stepLaw H C₀, p ∈ pool H C₀ := by
  classical
  rw [ae_iff, stepLaw, CodingDrawsSpec.stepLaw, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Measure.smul_apply, CodingDrawsSpec.primeLawInBin, Measure.uniformOfFinset,
    Measure.finsetSum_apply]
  have hz : ∑ p ∈ binPrimes i, ((binSize i : ℝ≥0∞)⁻¹ • Measure.dirac p)
      {p | p ∉ pool H C₀} = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hmem : p ∈ pool H C₀ := Finset.mem_biUnion.mpr ⟨i, hi, hp⟩
    have hm : MeasurableSet {p | p ∉ pool H C₀} := (pool H C₀).measurableSet.compl
    rw [Measure.smul_apply, Measure.dirac_apply' _ hm]
    simp [hmem]
  change ((binCount H C₀ : ℝ≥0∞)⁻¹) •
    (∑ p ∈ binPrimes i, ((binSize i : ℝ≥0∞)⁻¹ • Measure.dirac p)
      {p | p ∉ pool H C₀}) = 0
  rw [hz, smul_zero]

theorem multiplierLaw_ae_admissible {H : ℕ} {C₀ : ℝ} {j : ℕ}
    (hj : j ≤ walkLength H C₀) (hb : (bins H C₀).Nonempty)
    (hp : ∀ i ∈ bins H C₀, (binPrimes i).Nonempty) :
    ∀ᵐ b ∂multiplierLaw H C₀ j, AdmissibleMultiplier H C₀ b := by
  let : IsProbabilityMeasure (stepLaw H C₀) := stepLawProbability H C₀ hb hp
  have hs : MeasurableSet {b | AdmissibleMultiplier H C₀ b} :=
    Set.Countable.measurableSet (Set.to_countable _)
  change ∀ᵐ b ∂Measure.map multiplier (stepsLaw H C₀ j), AdmissibleMultiplier H C₀ b
  apply (ae_map_iff (measurable_multiplier j).aemeasurable hs).mpr
  have hall : ∀ᵐ steps ∂stepsLaw H C₀ j, ∀ t, steps t ∈ pool H C₀ := by
    apply ae_all_iff.mpr
    intro t
    let h := measurePreserving_eval (fun _ : Fin j => stepLaw H C₀) t
    have hm : MeasurableSet {p | p ∈ pool H C₀} := (pool H C₀).measurableSet
    change ∀ᵐ steps ∂Measure.pi (fun _ : Fin j => stepLaw H C₀), steps t ∈ pool H C₀
    apply (ae_map_iff h.measurable.aemeasurable hm).mp
    rw [h.map_eq]
    exact stepLaw_ae_mem_pool H C₀
  filter_upwards [hall] with steps hsteps
  exact ⟨j, hj, fun t => ⟨steps t, hsteps t⟩, rfl⟩

end

end OrdinaryV89.CodingDraws
