import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BLostBit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.LostBit

namespace ArithmeticShiftLaws.BLostBit

open OrdinaryV89.CodingLostBitSpec (omega)

theorem model : BLostBitSpecs.modelStatement :=
  ComplexShiftLimits.Companion.LostBit.model

theorem omegaMul : BLostBitSpecs.omegaMulStatement := by
  intro a b
  change (a.val * b.val).primeFactorsList.length = omega a + omega b
  exact ((Nat.perm_primeFactorsList_mul a.property.ne' b.property.ne').length_eq).trans
    List.length_append

theorem omegaPrime : BLostBitSpecs.omegaPrimeStatement := by
  intro p hp
  simp [omega, Nat.primeFactorsList_prime hp]

theorem productPrefix : BLostBitSpecs.productPrefixStatement :=
  ComplexShiftLimits.Companion.LostBit.productPrefix

theorem rawPrefix : BLostBitSpecs.rawPrefixStatement :=
  ComplexShiftLimits.Companion.LostBit.rawPrefix

theorem rawDilation : BLostBitSpecs.rawDilationStatement :=
  ComplexShiftLimits.Companion.LostBit.rawDilation

theorem prefixDilation : BLostBitSpecs.prefixDilationStatement :=
  ComplexShiftLimits.Companion.LostBit.prefixDilation

theorem firstBitInvariant : BLostBitSpecs.firstBitInvariantStatement :=
  ComplexShiftLimits.Companion.LostBit.firstBitInvariant

theorem firstBitFair : BLostBitSpecs.firstBitFairStatement :=
  ComplexShiftLimits.Companion.LostBit.firstBitFair

theorem firstBitIndependent : BLostBitSpecs.firstBitIndependentStatement := by
  intro a t ha
  exact ComplexShiftLimits.Companion.LostBit.lostBit a ha t

theorem noRecovery : BLostBitSpecs.noRecoveryStatement := by
  intro a t ha
  exact ComplexShiftLimits.Companion.LostBit.noRecovery a ha t

theorem noPrimeInverse : BLostBitSpecs.noPrimeInverseStatement :=
  ComplexShiftLimits.Companion.LostBit.noPrimeInverse

end ArithmeticShiftLaws.BLostBit
