import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGates
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGroups

open MeasureTheory OrdinaryV89

namespace ComplexShiftLimits.Companion.DivisorGatesSpec

noncomputable section

abbrev windowExponentType := AffineCentreSpec.windowExponentType
def windowExponentValue : windowExponentType := @AffineCentreSpec.windowExponent
abbrev cutoffCountType := AffineCentreSpec.cutoffCountType
def cutoffCountValue : cutoffCountType := @AffineCentreSpec.cutoffCount
abbrev extraCountType := AffineCentreSpec.extraCountType
def extraCountValue : extraCountType := @AffineCentreSpec.extraCount
abbrev primeWindowType := AffineCentreSpec.primeWindowType
def primeWindowValue : primeWindowType := @AffineCentreSpec.primeWindow
abbrev reciprocalSumType := AffineCentreSpec.reciprocalSumType
def reciprocalSumValue : reciprocalSumType := @AffineCentreSpec.reciprocalSum
abbrev productLengthType := AffineCentreSpec.productLengthType
def productLengthValue : productLengthType := @AffineCentreSpec.productLength
abbrev dividingPrimesType := AffineCentreSpec.dividingPrimesType
def dividingPrimesValue : dividingPrimesType := @AffineCentreSpec.dividingPrimes
abbrev divisibilityCountType := AffineCentreSpec.divisibilityCountType
def divisibilityCountValue : divisibilityCountType := @AffineCentreSpec.divisibilityCount
abbrev primeProductType := AffineCentreSpec.primeProductType
def primeProductValue : primeProductType := @AffineCentreSpec.primeProduct
abbrev divisorSetType := AffineCentreSpec.divisorSetType
def divisorSetValue : divisorSetType := @AffineCentreSpec.divisorSet
abbrev reciprocalMassType := AffineCentreSpec.reciprocalMassType
def reciprocalMassValue : reciprocalMassType := @AffineCentreSpec.reciprocalMass
abbrev divisorLawType := AffineCentreSpec.divisorLawType
def divisorLawValue : divisorLawType := @AffineCentreSpec.divisorLaw
abbrev cutoffType := AffineCentreSpec.cutoffType
def cutoffValue : cutoffType := @AffineCentreSpec.cutoff
abbrev eligibleDivisorsType := AffineCentreSpec.eligibleDivisorsType
def eligibleDivisorsValue : eligibleDivisorsType := @AffineCentreSpec.eligibleDivisors
abbrev eligibleCountType := AffineCentreSpec.eligibleCountType
def eligibleCountValue : eligibleCountType := @AffineCentreSpec.eligibleCount
abbrev centreWeightType := AffineCentreSpec.centreWeightType
def centreWeightValue : centreWeightType := @AffineCentreSpec.centreWeight
abbrev weightCapType := AffineCentreSpec.weightCapType
def weightCapValue : weightCapType := @AffineCentreSpec.weightCap

abbrev readingType := AffineGroupsSpec.readingType
def readingValue : readingType := @AffineGroupsSpec.Reading
abbrev primePartitionType := AffineGroupsSpec.primePartitionType
def primePartitionValue : primePartitionType := @AffineGroupsSpec.PrimePartition
abbrev readingsBelowType := AffineGroupsSpec.readingsBelowType
def readingsBelowValue : readingsBelowType := @AffineGroupsSpec.readingsBelow
abbrev affineValueType := AffineGroupsSpec.affineValueType
def affineValueValue : affineValueType := @AffineGroupsSpec.affineValue
abbrev primeDividesType := AffineGroupsSpec.primeDividesType
def primeDividesValue : primeDividesType := @AffineGroupsSpec.primeDivides
abbrev betaType := AffineGroupsSpec.betaType
def betaValue : betaType := @AffineGroupsSpec.beta
abbrev gateConstantType := AffineGroupsSpec.gateConstantType
def gateConstantValue : gateConstantType := @AffineGroupsSpec.gateConstant
abbrev divisionHitType := AffineGroupsSpec.divisionHitType
def divisionHitValue : divisionHitType := @AffineGroupsSpec.divisionHit
abbrev hitType := AffineGroupsSpec.hitType
def hitValue : hitType := @AffineGroupsSpec.hit
abbrev divisionGateType := AffineGroupsSpec.divisionGateType
def divisionGateValue : divisionGateType := @AffineGroupsSpec.divisionGate
abbrev gateType := AffineGroupsSpec.gateType
def gateValue : gateType := @AffineGroupsSpec.gate
abbrev gateAverageType := AffineGroupsSpec.gateAverageType
def gateAverageValue : gateAverageType := @AffineGroupsSpec.gateAverage

abbrev countTailType := Finset Nat.Primes → ℕ → ℝ
def countTailValue : countTailType := @AffineGatesSpec.countTail
abbrev intervalMassBoundType := ℝ → ℝ → ℝ → ℝ → Prop
def intervalMassBoundValue : intervalMassBoundType := @AffineGatesSpec.intervalMassBound

abbrev quotientType := ℕ+ → ProfiniteInt → ProfiniteInt
def quotientValue : quotientType := @CodingWeightSpec.quotient

def mem_primeWindow : Prop := AffineCentreSpec.memPrimeWindowStatement
def mem_dividingPrimes : Prop := AffineCentreSpec.memDividingPrimesStatement
def mem_divisorSet : Prop := AffineCentreSpec.memDivisorSetStatement
def divisorLaw_mass : Prop := AffineCentreSpec.divisorLawMassStatement
def centreWeight_eq_weight : Prop := AffineCentreSpec.centreWeightEqWeightStatement
def gateConstant_pos : Prop := AffineGroupsSpec.gateConstantPosStatement
def gateAverage_eq_zero_of_empty : Prop := AffineGroupsSpec.gateAverageEmptyStatement
def measurable_divisionGate : Prop := AffineGroupsSpec.measurableDivisionGateStatement
def measurable_gate : Prop := AffineGroupsSpec.measurableGateStatement
def measurable_gateAverage : Prop := AffineGroupsSpec.measurableGateAverageStatement
def mem_eligibleDivisors : Prop :=
  ∀ (E : Finset ℕ+) (P : Finset Nat.Primes) (b : ℕ)
      (z : ProfiniteInt) (e : ℕ+),
    letI : NeZero (e : ℕ) := ⟨e.ne_zero⟩
    e ∈ AffineCentreSpec.eligibleDivisors E P b z ↔
      e ∈ E ∧ ProfiniteInt.Divides (e : ℕ) z ∧
        AffineCentreSpec.divisibilityCount P (CodingWeightSpec.quotient e z) ≤ b

end

end ComplexShiftLimits.Companion.DivisorGatesSpec
