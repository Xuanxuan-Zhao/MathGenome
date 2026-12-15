import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPairData
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRisk
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws

open MeasureTheory
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingPairData

noncomputable section

abbrev unitCutoff : CodingPairDataSpec.unitCutoffType :=
  @CodingPairDataSpec.unitCutoff
abbrev weightedPrefix : CodingPairDataSpec.weightedPrefixType :=
  @CodingPairDataSpec.weightedPrefix
abbrev weightedExpectation : CodingPairDataSpec.weightedExpectationType :=
  @CodingPairDataSpec.weightedExpectation
abbrev dilatedRisk : CodingPairDataSpec.dilatedRiskType :=
  @CodingPairDataSpec.dilatedRisk
abbrev weightedSampleLaw : CodingPairDataSpec.weightedSampleLawType :=
  @CodingPairDataSpec.weightedSampleLaw
abbrev meanDilatedRisk : CodingPairDataSpec.meanDilatedRiskType :=
  @CodingPairDataSpec.meanDilatedRisk
abbrev PoolPrime : CodingPairDataSpec.poolPrimeType :=
  @CodingPairDataSpec.PoolPrime
abbrev PrimePair : CodingPairDataSpec.primePairType :=
  @CodingPairDataSpec.PrimePair
abbrev binExponent : CodingPairDataSpec.binExponentType :=
  @CodingPairDataSpec.binExponent
abbrev binIndex : CodingPairDataSpec.binIndexType :=
  @CodingPairDataSpec.binIndex
abbrev pairProduct : CodingPairDataSpec.pairProductType :=
  @CodingPairDataSpec.pairProduct
abbrev pairBinIndex : CodingPairDataSpec.pairBinIndexType :=
  @CodingPairDataSpec.pairBinIndex
abbrev pairBinSize : CodingPairDataSpec.pairBinSizeType :=
  @CodingPairDataSpec.pairBinSize
abbrev pairCoefficient : CodingPairDataSpec.pairCoefficientType :=
  @CodingPairDataSpec.pairCoefficient
abbrev AdmissiblePairExchange : CodingPairDataSpec.admissiblePairExchangeType :=
  @CodingPairDataSpec.AdmissiblePairExchange
abbrev admissiblePairExchanges : CodingPairDataSpec.admissiblePairExchangesType :=
  @CodingPairDataSpec.admissiblePairExchanges
abbrev PairDivides : CodingPairDataSpec.pairDividesType :=
  @CodingPairDataSpec.PairDivides
abbrev exchangeWeight : CodingPairDataSpec.exchangeWeightType :=
  @CodingPairDataSpec.exchangeWeight
abbrev gainWeight : CodingPairDataSpec.gainWeightType :=
  @CodingPairDataSpec.gainWeight

theorem binExponent_correct : CodingPairDataSpec.binExponentCorrectStatement := by
  intro H C₀ p i
  have hp : p.val ∈ CodingDrawsSpec.binPrimes (binExponent p).val :=
    (Finset.mem_biUnion.mp p.property).choose_spec.2
  refine ⟨fun hi => Subtype.ext ?_, fun h => h ▸ hp⟩
  have h₁ := (OrdinaryV89.CodingDraws.memBinPrimes _ _).mp hp
  have h₂ := (OrdinaryV89.CodingDraws.memBinPrimes _ _).mp hi
  apply le_antisymm
  · by_contra! h
    exact (not_lt_of_ge
      (h₂.2.trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt h)))) h₁.1
  · by_contra! h
    exact (not_lt_of_ge
      (h₁.2.trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt h)))) h₂.1

private theorem prefix_map_residue {Ω : Type*} [MeasurableSpace Ω]
    (P : CodingModelSpec.PrefixModel Ω) (k : CodingModelSpec.Cutoff) :
    Measure.map P.z (P.M k) = ProfiniteInt.haar := by
  have hm : Measurable (fun x => (P.u x, P.z x)) :=
    P.measurable_u.prodMk P.measurable_z
  have hreal : CodingModelSpec.uniformPrefix k Set.univ = 1 := by
    let := P.probability k
    have h := congrArg (fun μ : Measure (ℝ × ProfiniteInt) => μ Set.univ) (P.joint_law k)
    change Measure.map (fun x => (P.u x, P.z x)) (P.M k) Set.univ =
      ((CodingModelSpec.uniformPrefix k).prod ProfiniteInt.haar) Set.univ at h
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ] at h
    have hhaar : ProfiniteInt.haar Set.univ = 1 := measure_univ
    rw [← Set.univ_prod_univ (α := ℝ) (β := ProfiniteInt), Measure.prod_prod,
      hhaar, mul_one] at h
    exact h.symm
  change Measure.map (Prod.snd ∘ fun x => (P.u x, P.z x)) (P.M k) = _
  rw [← Measure.map_map measurable_snd hm, P.joint_law, Measure.map_snd_prod, hreal, one_smul]

theorem weightedPrefix_mass : CodingPairDataSpec.weightedPrefixMassStatement := by
  intro Ω mΩ primes P π wIn
  have hw := (OrdinaryV89.CodingWeight.measurable_weight π wIn).ennreal_ofReal
  change (CodingPairDataSpec.weightedPrefix P π wIn) Set.univ = _
  rw [CodingPairDataSpec.weightedPrefix, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← lintegral_map hw P.measurable_z, prefix_map_residue]

private theorem weight_nonneg {primes : Finset Nat.Primes}
    (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (z : ProfiniteInt) : 0 ≤ CodingWeightSpec.weight π wIn z := by
  classical
  unfold CodingWeightSpec.weight
  apply Finset.sum_nonneg
  intro a _
  split
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (π.nonneg a)) (wIn.bounds _).1
  · exact le_rfl

theorem weightedExpectation_eq : CodingPairDataSpec.weightedExpectationFormulaStatement := by
  intro Ω mΩ primes P π wIn F
  have hw : Measurable (fun x => CodingWeightSpec.weight π wIn (P.z x)) :=
    (OrdinaryV89.CodingWeight.measurable_weight π wIn).comp P.measurable_z
  unfold CodingPairDataSpec.weightedExpectation CodingPairDataSpec.weightedPrefix
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
  simp only [ENNReal.toReal_ofReal (weight_nonneg π wIn _), smul_eq_mul]

end

end OrdinaryV89.CodingPairData
