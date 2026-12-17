import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Residues
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorGates

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.DGateDataSpecs

noncomputable section

open ComplexShiftLimits.Companion

abbrev windowExponentType := DivisorGatesSpec.windowExponentType
def windowExponentValue : windowExponentType := DivisorGatesSpec.windowExponentValue

abbrev cutoffCountType := DivisorGatesSpec.cutoffCountType
def cutoffCountValue : cutoffCountType := DivisorGatesSpec.cutoffCountValue

abbrev extraCountType := DivisorGatesSpec.extraCountType
def extraCountValue : extraCountType := DivisorGatesSpec.extraCountValue

abbrev primeWindowType := DivisorGatesSpec.primeWindowType
def primeWindowValue : primeWindowType := DivisorGatesSpec.primeWindowValue

abbrev reciprocalSumType := DivisorGatesSpec.reciprocalSumType
def reciprocalSumValue : reciprocalSumType := DivisorGatesSpec.reciprocalSumValue

abbrev productLengthType := DivisorGatesSpec.productLengthType
def productLengthValue : productLengthType := DivisorGatesSpec.productLengthValue

abbrev dividingPrimesType := DivisorGatesSpec.dividingPrimesType
def dividingPrimesValue : dividingPrimesType := DivisorGatesSpec.dividingPrimesValue

abbrev divisibilityCountType := DivisorGatesSpec.divisibilityCountType
def divisibilityCountValue : divisibilityCountType := DivisorGatesSpec.divisibilityCountValue

abbrev primeProductType := DivisorGatesSpec.primeProductType
def primeProductValue : primeProductType := DivisorGatesSpec.primeProductValue

abbrev divisorSetType := DivisorGatesSpec.divisorSetType
def divisorSetValue : divisorSetType := DivisorGatesSpec.divisorSetValue

abbrev reciprocalMassType := DivisorGatesSpec.reciprocalMassType
def reciprocalMassValue : reciprocalMassType := DivisorGatesSpec.reciprocalMassValue

abbrev divisorLawType := DivisorGatesSpec.divisorLawType
def divisorLawValue : divisorLawType := DivisorGatesSpec.divisorLawValue

abbrev cutoffType := DivisorGatesSpec.cutoffType
def cutoffValue : cutoffType := DivisorGatesSpec.cutoffValue

abbrev eligibleDivisorsType := DivisorGatesSpec.eligibleDivisorsType
def eligibleDivisorsValue : eligibleDivisorsType := DivisorGatesSpec.eligibleDivisorsValue

abbrev eligibleCountType := DivisorGatesSpec.eligibleCountType
def eligibleCountValue : eligibleCountType := DivisorGatesSpec.eligibleCountValue

abbrev centreWeightType := DivisorGatesSpec.centreWeightType
def centreWeightValue : centreWeightType := DivisorGatesSpec.centreWeightValue

abbrev weightCapType := DivisorGatesSpec.weightCapType
def weightCapValue : weightCapType := DivisorGatesSpec.weightCapValue

abbrev readingType := DivisorGatesSpec.readingType
def readingValue : readingType := DivisorGatesSpec.readingValue

abbrev primePartitionType := DivisorGatesSpec.primePartitionType
def primePartitionValue : primePartitionType := DivisorGatesSpec.primePartitionValue

abbrev readingsBelowType := DivisorGatesSpec.readingsBelowType
def readingsBelowValue : readingsBelowType := DivisorGatesSpec.readingsBelowValue

abbrev affineValueType := DivisorGatesSpec.affineValueType
def affineValueValue : affineValueType := DivisorGatesSpec.affineValueValue

abbrev primeDividesType := DivisorGatesSpec.primeDividesType
def primeDividesValue : primeDividesType := DivisorGatesSpec.primeDividesValue

abbrev betaType := DivisorGatesSpec.betaType
def betaValue : betaType := DivisorGatesSpec.betaValue

abbrev gateConstantType := DivisorGatesSpec.gateConstantType
def gateConstantValue : gateConstantType := DivisorGatesSpec.gateConstantValue

abbrev divisionHitType := DivisorGatesSpec.divisionHitType
def divisionHitValue : divisionHitType := DivisorGatesSpec.divisionHitValue

abbrev hitType := DivisorGatesSpec.hitType
def hitValue : hitType := DivisorGatesSpec.hitValue

abbrev divisionGateType := DivisorGatesSpec.divisionGateType
def divisionGateValue : divisionGateType := DivisorGatesSpec.divisionGateValue

abbrev gateType := DivisorGatesSpec.gateType
def gateValue : gateType := DivisorGatesSpec.gateValue

abbrev gateAverageType := DivisorGatesSpec.gateAverageType
def gateAverageValue : gateAverageType := DivisorGatesSpec.gateAverageValue

abbrev quotientType := DivisorGatesSpec.quotientType
def quotientValue : quotientType := DivisorGatesSpec.quotientValue

/-- A family chosen before sampling is balanced when each group has the limiting
reciprocal mass of one reading and slot. -/
abbrev balancedType :=
  ∀ (lambda : ℝ) (r : ℕ),
    (∀ Y : ℝ, primePartitionValue (primeWindowValue lambda Y) r (extraCountValue lambda)) → Prop

def balancedValue : balancedType := fun lambda r partitions =>
  ∀ i, Tendsto (fun Y => reciprocalSumValue ((partitions Y).groups i)) atTop
    (𝓝 (betaValue lambda r))

def memPrimeWindowStatement : Prop := DivisorGatesSpec.mem_primeWindow
def memDivisorSetStatement : Prop := DivisorGatesSpec.mem_divisorSet
def divisorLawMassStatement : Prop := DivisorGatesSpec.divisorLaw_mass
def centreWeightEqWeightStatement : Prop := DivisorGatesSpec.centreWeight_eq_weight
def gateConstantPosStatement : Prop := DivisorGatesSpec.gateConstant_pos
def gateAverageEmptyStatement : Prop := DivisorGatesSpec.gateAverage_eq_zero_of_empty
def measurableDivisionGateStatement : Prop := DivisorGatesSpec.measurable_divisionGate
def measurableGateStatement : Prop := DivisorGatesSpec.measurable_gate
def measurableGateAverageStatement : Prop := DivisorGatesSpec.measurable_gateAverage

/-- The count includes every prime whose residue vanishes, including at a zero
local coordinate. -/
def memDividingPrimesStatement : Prop :=
  ∀ (P : Finset Nat.Primes) (z : ResidueSpecs.profiniteIntValue) (p : Nat.Primes),
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    p ∈ dividingPrimesValue P z ↔ p ∈ P ∧ ResidueSpecs.dividesValue p.val z

def memEligibleDivisorsStatement : Prop :=
  ∀ (E : Finset ℕ+) (P : Finset Nat.Primes) (b : ℕ)
      (z : ResidueSpecs.profiniteIntValue) (e : ℕ+),
    letI : NeZero (e : ℕ) := ⟨e.ne_zero⟩
    e ∈ eligibleDivisorsValue E P b z ↔
      e ∈ E ∧ ResidueSpecs.dividesValue (e : ℕ) z ∧
        divisibilityCountValue P (quotientValue e z) ≤ b

def quotientMulStatement : Prop :=
  ∀ (e : ℕ+) (z : ResidueSpecs.profiniteIntValue),
    quotientValue e (((e : ℕ) : ResidueSpecs.profiniteIntValue) * z) = z

def mulQuotientStatement : Prop :=
  ∀ (e : ℕ+) (z : ResidueSpecs.profiniteIntValue),
    letI : NeZero (e : ℕ) := ⟨e.ne_zero⟩
    ResidueSpecs.dividesValue (e : ℕ) z →
      ((e : ℕ) : ResidueSpecs.profiniteIntValue) * quotientValue e z = z

def measurableQuotientStatement : Prop := ∀ e : ℕ+, Measurable (quotientValue e)

def readingsEventuallyBelowStatement : Prop :=
  ∀ {r : ℕ} (readings : Fin r → readingValue),
    ∀ᶠ Y : ℝ in atTop, readingsBelowValue readings Y

end

end ArithmeticShiftLaws.DGateDataSpecs
