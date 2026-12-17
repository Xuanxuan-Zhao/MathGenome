import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BScores
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PairGain

open Filter MeasureTheory
open scoped BigOperators

namespace ArithmeticShiftLaws.BPairGainSpecs

noncomputable section

open ComplexShiftLimits.Companion OrdinaryV89

abbrev primePairType := ℕ → ℝ → Type
abbrev primePairValue : primePairType :=
  fun H C => BScoresSpecs.poolPrimeValue H C × BScoresSpecs.poolPrimeValue H C

abbrev binExponentType := PairGainSpec.binExponentType
abbrev binExponentValue : binExponentType := @PairGainSpec.binExponent
abbrev binIndexType := PairGainSpec.binIndexType
abbrev binIndexValue : binIndexType := @PairGainSpec.binIndex

abbrev pairProductType := ∀ {H : ℕ} {C : ℝ}, primePairValue H C → ℕ
abbrev pairProductValue : pairProductType := @PairGainSpec.pairProduct
abbrev pairBinIndexType := pairProductType
abbrev pairBinIndexValue : pairBinIndexType := @PairGainSpec.pairBinIndex
abbrev pairBinSizeType := pairProductType
abbrev pairBinSizeValue : pairBinSizeType := @PairGainSpec.pairBinSize

abbrev pairCoefficientType := ∀ {H : ℕ} {C : ℝ}, primePairValue H C → primePairValue H C → ℝ
abbrev pairCoefficientValue : pairCoefficientType := @PairGainSpec.pairCoefficient

abbrev admissiblePairExchangeType := PairGainSpec.admissiblePairExchangeType
abbrev admissiblePairExchangeValue : admissiblePairExchangeType :=
  @PairGainSpec.admissiblePairExchange
abbrev admissiblePairExchangesType := PairGainSpec.admissiblePairExchangesType
abbrev admissiblePairExchangesValue : admissiblePairExchangesType :=
  @PairGainSpec.admissiblePairExchanges

abbrev pairDividesType := PairGainSpec.pairDividesType
abbrev pairDividesValue : pairDividesType := @PairGainSpec.pairDivides

abbrev boundedGainWeightType := ℕ → ℝ → ℕ → ResidueSpecs.profiniteIntValue → ℝ
abbrev boundedGainWeightValue : boundedGainWeightType := PairGainSpec.boundedGainWeight

def binExponentCorrectStatement : Prop :=
  ∀ {H : ℕ} {C : ℝ} (p : BScoresSpecs.poolPrimeValue H C) (i : ↥(BScoresSpecs.binsValue H C)),
    p.val ∈ BScoresSpecs.binPrimesValue i.val ↔ binExponentValue p = i

def symmetryStatement : Prop :=
  ∀ {H : ℕ} {C : ℝ} (r q : primePairValue H C),
    pairCoefficientValue r q = pairCoefficientValue q r

def columnBoundStatement : Prop :=
  ∀ {H : ℕ} {C : ℝ} (q : primePairValue H C),
    ∑ r : primePairValue H C, pairCoefficientValue r q ≤ 1

def productComparisonStatement : Prop :=
  ∀ {H : ℕ} {C : ℝ} (r q : primePairValue H C),
    pairBinIndexValue r = pairBinIndexValue q →
    (1 / 4 : ℝ) ≤ (pairProductValue q : ℝ) / pairProductValue r ∧
      (pairProductValue q : ℝ) / pairProductValue r ≤ 4

def sizeComparisonStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ C D : ℝ, BScoresSpecs.allowedParametersValue C D →
      ∀ᶠ H : ℕ in atTop,
        ∀ r q : primePairValue H C, pairBinIndexValue r = pairBinIndexValue q →
          (pairBinSizeValue q : ℝ) ≤ K * (pairBinSizeValue r : ℝ) ∧
          (pairBinSizeValue r : ℝ) ≤ K * (pairBinSizeValue q : ℝ)

open scoped Classical in
/-- The finite exchange sum divided by the squared truncated total valuation.
A zero pool coordinate gives infinite valuation and the representative takes value zero. -/
def gainFormulaStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ) (b : ℕ) (z : ResidueSpecs.profiniteIntValue),
    boundedGainWeightValue H C b z =
      if ∀ p ∈ BScoresSpecs.poolValue H C, z p ≠ 0 then
        (∑ a ∈ (admissiblePairExchangesValue H C b).filter
            (fun a => pairProductValue a.1 < pairProductValue a.2),
          if pairDividesValue a.2 z then pairCoefficientValue a.1 a.2 else 0) /
          (BScoresSpecs.totalValuationAtLeastOneValue H C z : ℝ) ^ 2
      else 0

def gainPointwiseStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ) (b : ℕ),
    Measurable (boundedGainWeightValue H C b) ∧
    (∀ z, 0 ≤ boundedGainWeightValue H C b z ∧ boundedGainWeightValue H C b z ≤ 1) ∧
    boundedGainWeightValue H C b =ᵐ[ResidueSpecs.haarValue] CodingPairDataSpec.gainWeight H C b

def gainDependsOnValuationsStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ) (b : ℕ) (z y : ResidueSpecs.profiniteIntValue),
    (∀ p ∈ BScoresSpecs.poolValue H C,
      ResidueSpecs.extendedValuationValue p z = ResidueSpecs.extendedValuationValue p y) →
    boundedGainWeightValue H C b z = boundedGainWeightValue H C b y

def gainLowerStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ C D : ℝ, BScoresSpecs.allowedParametersValue C D →
      ∀ᶠ H : ℕ in atTop, ∀ b : ℕ, BScoresSpecs.admissibleMultiplierValue H C b →
        c ≤ ∫ z, boundedGainWeightValue H C b z ∂ResidueSpecs.haarValue

end

end ArithmeticShiftLaws.BPairGainSpecs
