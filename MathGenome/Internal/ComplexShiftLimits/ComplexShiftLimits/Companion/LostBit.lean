import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.LostBit
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.LostBit
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.Companion.LostBit

open OrdinaryV89
open OrdinaryV89.CodingModelSpec (PrefixData)
open OrdinaryV89.CodingLostBitSpec (Sample time prefixLaw cutoff raw)

theorem productPrefix : LostBitSpec.productPrefixStatement :=
  ShiftLimits.Coding.LostBit.productPrefix

theorem rawPrefix : LostBitSpec.rawPrefixStatement :=
  ShiftLimits.Coding.LostBit.rawPrefix

theorem rawDilation : LostBitSpec.rawDilationStatement :=
  ShiftLimits.Coding.LostBit.rawDilation

theorem prefixDilation : LostBitSpec.prefixDilationStatement :=
  ShiftLimits.Coding.LostBit.prefixDilation

theorem firstBitInvariant : LostBitSpec.firstBitInvariantStatement :=
  ShiftLimits.Coding.LostBit.firstBitInvariant

theorem firstBitFair : LostBitSpec.firstBitFairStatement :=
  ShiftLimits.Coding.LostBit.firstBitFair

theorem lostBit : LostBitSpec.lostBitStatement :=
  ShiftLimits.Coding.LostBit.lostBit

theorem noRecovery : LostBitSpec.noRecoveryStatement :=
  ShiftLimits.Coding.LostBit.noRecovery

theorem noInverse : LostBitSpec.noInverseStatement :=
  ShiftLimits.Coding.LostBit.noInverse

theorem noPrimeInverse : LostBitSpec.noPrimeInverseStatement := by
  intro P hM hD p hp
  exact noInverse P hM hD p hp.one_lt

private theorem raw_eq (P : PrefixData Sample) (hu : P.u = time) (hM : P.M = prefixLaw) :
    CodingRawSpec.raw P = raw := by
  symm
  apply (CodingRaw.uniqueRaw P).2
  intro t
  have hcutoff : P.cutoffEvent t = cutoff t := by
    simp only [PrefixData.cutoffEvent, hu, cutoff]
  rw [hcutoff, hM]
  exact rawPrefix t

theorem model : LostBitSpec.modelStatement := by
  obtain ⟨P, hu, hz, hM, hS, hD, hphase, hlaw, hinvariant, hinverse⟩ :=
    ShiftLimits.Coding.LostBit.model
  exact ⟨P, hu, hz, hM, hS, hD, hphase, raw_eq P hu hM, hlaw, hinvariant, hinverse⟩

end ComplexShiftLimits.Companion.LostBit
