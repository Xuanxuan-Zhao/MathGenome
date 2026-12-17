import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ScoreData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPairGain

/-! The symmetric exchange coefficients and the unweighted Haar gain
in Section 9 of the arithmetic companion. -/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.Companion.PairGainSpec

open OrdinaryV89

noncomputable section

abbrev poolPrimeType := CodingPairDataSpec.poolPrimeType
abbrev primePairType := CodingPairDataSpec.primePairType
abbrev binExponentType := CodingPairDataSpec.binExponentType
abbrev binIndexType := CodingPairDataSpec.binIndexType
abbrev pairProductType := CodingPairDataSpec.pairProductType
abbrev pairBinIndexType := CodingPairDataSpec.pairBinIndexType
abbrev pairBinSizeType := CodingPairDataSpec.pairBinSizeType
abbrev pairCoefficientType := CodingPairDataSpec.pairCoefficientType
abbrev admissiblePairExchangeType := CodingPairDataSpec.admissiblePairExchangeType
abbrev admissiblePairExchangesType := CodingPairDataSpec.admissiblePairExchangesType
abbrev pairDividesType := CodingPairDataSpec.pairDividesType
abbrev boundedGainWeightType := CodingPairDataSpec.gainWeightType

open CodingPairDataSpec in
section

abbrev poolPrime : poolPrimeType := PoolPrime
abbrev primePair : primePairType := PrimePair
abbrev binExponent : binExponentType := CodingPairDataSpec.binExponent
abbrev binIndex : binIndexType := CodingPairDataSpec.binIndex
abbrev pairProduct : pairProductType := CodingPairDataSpec.pairProduct
abbrev pairBinIndex : pairBinIndexType := CodingPairDataSpec.pairBinIndex
abbrev pairBinSize : pairBinSizeType := CodingPairDataSpec.pairBinSize
abbrev pairCoefficient : pairCoefficientType := CodingPairDataSpec.pairCoefficient
abbrev admissiblePairExchange : admissiblePairExchangeType := AdmissiblePairExchange
abbrev admissiblePairExchanges : admissiblePairExchangesType :=
  CodingPairDataSpec.admissiblePairExchanges
abbrev pairDivides : pairDividesType := PairDivides

/-- The source's `Q_b`, with value zero when any pool valuation is infinite. -/
abbrev boundedGainWeight : boundedGainWeightType := CodingPairGainSpec.boundedGainWeight

end

def symmetryStatement : Prop :=
  ∀ {H : ℕ} {C : ℝ} (r q : primePair H C), pairCoefficient r q = pairCoefficient q r

def columnBoundStatement : Prop :=
  ∀ {H : ℕ} {C : ℝ} (q : primePair H C),
    ∑ r : primePair H C, pairCoefficient r q ≤ 1

def productComparisonStatement : Prop :=
  ∀ {H : ℕ} {C : ℝ} (r q : primePair H C), pairBinIndex r = pairBinIndex q →
    1 / 4 ≤ (pairProduct q : ℝ) / pairProduct r ∧
      (pairProduct q : ℝ) / pairProduct r ≤ 4

def sizeComparisonStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ C D : ℝ, ScoreDataSpec.AllowedParameters C D →
    ∀ᶠ H : ℕ in atTop,
      ∀ r q : primePair H C, pairBinIndex r = pairBinIndex q →
        (pairBinSize q : ℝ) ≤ K * (pairBinSize r : ℝ) ∧
          (pairBinSize r : ℝ) ≤ K * (pairBinSize q : ℝ)

/-- The a.e. equality identifies the extension with the quotient of the
finite exchange sum by the square of the truncated total valuation. -/
def gainPointwiseStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ) (b : ℕ),
    Measurable (boundedGainWeight H C b) ∧
    (∀ z, 0 ≤ boundedGainWeight H C b z ∧ boundedGainWeight H C b z ≤ 1) ∧
    boundedGainWeight H C b =ᵐ[ProfiniteInt.haar] CodingPairDataSpec.gainWeight H C b

/-- An absolute positive constant works for every fixed allowed parameter pair,
eventually in height and uniformly in the admissible multiplier. -/
def gainLowerStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ C D : ℝ, ScoreDataSpec.AllowedParameters C D →
    ∀ᶠ H : ℕ in atTop, ∀ b : ℕ, ScoreDataSpec.AdmissibleMultiplier H C b →
      c ≤ ∫ z, boundedGainWeight H C b z ∂ProfiniteInt.haar

end

end ComplexShiftLimits.Companion.PairGainSpec
