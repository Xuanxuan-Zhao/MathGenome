import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorGates
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineGroups

open OrdinaryV89

namespace ComplexShiftLimits.Companion.DivisorGates

noncomputable section

abbrev windowExponent : DivisorGatesSpec.windowExponentType := @AffineCentreSpec.windowExponent
abbrev cutoffCount : DivisorGatesSpec.cutoffCountType := @AffineCentreSpec.cutoffCount
abbrev extraCount : DivisorGatesSpec.extraCountType := @AffineCentreSpec.extraCount
abbrev primeWindow : DivisorGatesSpec.primeWindowType := @AffineCentreSpec.primeWindow
abbrev reciprocalSum : DivisorGatesSpec.reciprocalSumType := @AffineCentreSpec.reciprocalSum
abbrev productLength : DivisorGatesSpec.productLengthType := @AffineCentreSpec.productLength
abbrev dividingPrimes : DivisorGatesSpec.dividingPrimesType := @AffineCentreSpec.dividingPrimes
abbrev divisibilityCount : DivisorGatesSpec.divisibilityCountType := @AffineCentreSpec.divisibilityCount
abbrev primeProduct : DivisorGatesSpec.primeProductType := @AffineCentreSpec.primeProduct
abbrev divisorSet : DivisorGatesSpec.divisorSetType := @AffineCentreSpec.divisorSet
abbrev reciprocalMass : DivisorGatesSpec.reciprocalMassType := @AffineCentreSpec.reciprocalMass
abbrev divisorLaw : DivisorGatesSpec.divisorLawType := @AffineCentreSpec.divisorLaw
abbrev cutoff : DivisorGatesSpec.cutoffType := @AffineCentreSpec.cutoff
abbrev eligibleDivisors : DivisorGatesSpec.eligibleDivisorsType := @AffineCentreSpec.eligibleDivisors
abbrev eligibleCount : DivisorGatesSpec.eligibleCountType := @AffineCentreSpec.eligibleCount
abbrev centreWeight : DivisorGatesSpec.centreWeightType := @AffineCentreSpec.centreWeight
abbrev weightCap : DivisorGatesSpec.weightCapType := @AffineCentreSpec.weightCap

abbrev Reading : DivisorGatesSpec.readingType := @AffineGroupsSpec.Reading
abbrev PrimePartition : DivisorGatesSpec.primePartitionType := @AffineGroupsSpec.PrimePartition
abbrev readingsBelow : DivisorGatesSpec.readingsBelowType := @AffineGroupsSpec.readingsBelow
abbrev affineValue : DivisorGatesSpec.affineValueType := @AffineGroupsSpec.affineValue
abbrev primeDivides : DivisorGatesSpec.primeDividesType := @AffineGroupsSpec.primeDivides
abbrev beta : DivisorGatesSpec.betaType := @AffineGroupsSpec.beta
abbrev gateConstant : DivisorGatesSpec.gateConstantType := @AffineGroupsSpec.gateConstant
abbrev divisionHit : DivisorGatesSpec.divisionHitType := @AffineGroupsSpec.divisionHit
abbrev hit : DivisorGatesSpec.hitType := @AffineGroupsSpec.hit
abbrev divisionGate : DivisorGatesSpec.divisionGateType := @AffineGroupsSpec.divisionGate
abbrev gate : DivisorGatesSpec.gateType := @AffineGroupsSpec.gate
abbrev gateAverage : DivisorGatesSpec.gateAverageType := @AffineGroupsSpec.gateAverage

abbrev countTail : DivisorGatesSpec.countTailType := @AffineGatesSpec.countTail
abbrev intervalMassBound : DivisorGatesSpec.intervalMassBoundType := @AffineGatesSpec.intervalMassBound

abbrev quotient : DivisorGatesSpec.quotientType := @CodingWeightSpec.quotient

theorem mem_primeWindow : DivisorGatesSpec.mem_primeWindow :=
  AffineCentre.mem_primeWindow

theorem mem_dividingPrimes : DivisorGatesSpec.mem_dividingPrimes :=
  AffineCentre.mem_dividingPrimes

theorem mem_divisorSet : DivisorGatesSpec.mem_divisorSet :=
  AffineCentre.mem_divisorSet

theorem divisorLaw_mass : DivisorGatesSpec.divisorLaw_mass :=
  AffineCentre.divisorLaw_mass

theorem centreWeight_eq_weight : DivisorGatesSpec.centreWeight_eq_weight :=
  AffineCentre.centreWeight_eq_weight

theorem gateConstant_pos : DivisorGatesSpec.gateConstant_pos :=
  AffineGroups.gateConstant_pos

theorem gateAverage_eq_zero_of_empty : DivisorGatesSpec.gateAverage_eq_zero_of_empty :=
  @AffineGroups.gateAverage_eq_zero_of_empty

theorem measurable_divisionGate : DivisorGatesSpec.measurable_divisionGate :=
  @AffineGroups.measurable_divisionGate

theorem measurable_gate : DivisorGatesSpec.measurable_gate :=
  @AffineGroups.measurable_gate

theorem measurable_gateAverage : DivisorGatesSpec.measurable_gateAverage :=
  @AffineGroups.measurable_gateAverage

theorem mem_eligibleDivisors : DivisorGatesSpec.mem_eligibleDivisors := by
  classical
  intro E P b z e
  let : NeZero (e : ℕ) := ⟨e.ne_zero⟩
  simp [AffineCentreSpec.eligibleDivisors, AffineCentreSpec.cutoff, ite_eq_left_iff]

end

end ComplexShiftLimits.Companion.DivisorGates
