import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DGateData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.DivisorGates

open Filter

namespace ArithmeticShiftLaws.DGateData

noncomputable section

open ComplexShiftLimits.Companion

abbrev windowExponent := @DivisorGates.windowExponent
abbrev cutoffCount := @DivisorGates.cutoffCount
abbrev extraCount := @DivisorGates.extraCount
abbrev primeWindow := @DivisorGates.primeWindow
abbrev reciprocalSum := @DivisorGates.reciprocalSum
abbrev productLength := @DivisorGates.productLength
abbrev dividingPrimes := @DivisorGates.dividingPrimes
abbrev divisibilityCount := @DivisorGates.divisibilityCount
abbrev primeProduct := @DivisorGates.primeProduct
abbrev divisorSet := @DivisorGates.divisorSet
abbrev reciprocalMass := @DivisorGates.reciprocalMass
abbrev divisorLaw := @DivisorGates.divisorLaw
abbrev cutoff := @DivisorGates.cutoff
abbrev eligibleDivisors := @DivisorGates.eligibleDivisors
abbrev eligibleCount := @DivisorGates.eligibleCount
abbrev centreWeight := @DivisorGates.centreWeight
abbrev weightCap := @DivisorGates.weightCap
abbrev Reading := @DivisorGates.Reading
abbrev PrimePartition := @DivisorGates.PrimePartition
abbrev readingsBelow := @DivisorGates.readingsBelow
abbrev affineValue := @DivisorGates.affineValue
abbrev primeDivides := @DivisorGates.primeDivides
abbrev beta := @DivisorGates.beta
abbrev gateConstant := @DivisorGates.gateConstant
abbrev divisionHit := @DivisorGates.divisionHit
abbrev hit := @DivisorGates.hit
abbrev divisionGate := @DivisorGates.divisionGate
abbrev gate := @DivisorGates.gate
abbrev gateAverage := @DivisorGates.gateAverage
abbrev quotient := @DivisorGates.quotient

/-- Each reading and extra-prime slot has limiting reciprocal mass `beta lambda r`. -/
abbrev Balanced := DGateDataSpecs.balancedValue

theorem memPrimeWindow : DGateDataSpecs.memPrimeWindowStatement :=
  DivisorGates.mem_primeWindow

theorem memDivisorSet : DGateDataSpecs.memDivisorSetStatement :=
  DivisorGates.mem_divisorSet

theorem divisorLawMass : DGateDataSpecs.divisorLawMassStatement :=
  DivisorGates.divisorLaw_mass

theorem centreWeightEqWeight : DGateDataSpecs.centreWeightEqWeightStatement :=
  DivisorGates.centreWeight_eq_weight

theorem gateConstantPos : DGateDataSpecs.gateConstantPosStatement :=
  DivisorGates.gateConstant_pos

theorem gateAverageEmpty : DGateDataSpecs.gateAverageEmptyStatement :=
  DivisorGates.gateAverage_eq_zero_of_empty

theorem measurableDivisionGate : DGateDataSpecs.measurableDivisionGateStatement :=
  DivisorGates.measurable_divisionGate

theorem measurableGate : DGateDataSpecs.measurableGateStatement :=
  DivisorGates.measurable_gate

theorem measurableGateAverage : DGateDataSpecs.measurableGateAverageStatement :=
  DivisorGates.measurable_gateAverage

theorem memDividingPrimes : DGateDataSpecs.memDividingPrimesStatement :=
  DivisorGates.mem_dividingPrimes

theorem memEligibleDivisors : DGateDataSpecs.memEligibleDivisorsStatement :=
  DivisorGates.mem_eligibleDivisors

theorem quotientMul : DGateDataSpecs.quotientMulStatement :=
  OrdinaryV89.CodingWeight.quotient_mul

theorem mulQuotient : DGateDataSpecs.mulQuotientStatement :=
  OrdinaryV89.CodingWeight.mul_quotient

theorem measurableQuotient : DGateDataSpecs.measurableQuotientStatement :=
  OrdinaryV89.CodingWeight.measurable_quotient

theorem readingsEventuallyBelow : DGateDataSpecs.readingsEventuallyBelowStatement := by
  intro r readings
  change ∀ᶠ Y : ℝ in atTop, ∀ l : Fin r,
    (((readings l).slope : ℕ) : ℝ) < Y ∧ ((readings l).intercept.natAbs : ℝ) < Y
  exact Filter.eventually_all.mpr fun l =>
    (eventually_gt_atTop _).and (eventually_gt_atTop _)

end

end ArithmeticShiftLaws.DGateData
