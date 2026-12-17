import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountRows
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountingFunctions

namespace ArithmeticShiftLaws

noncomputable section

abbrev countPrimeReciprocalSum := CountRowsSpec.countPrimeReciprocalSum
abbrev centeredOmega := CountRowsSpec.centeredOmega
abbrev omegaSign := CountRowsSpec.omegaSign
abbrev parityMaskedOmegaSign := CountRowsSpec.parityMaskedOmegaSign
abbrev poissonPrimeBand := CountRowsSpec.poissonPrimeBand
abbrev poissonPrimeCount := CountRowsSpec.poissonPrimeCount
abbrev divisorCount := CountRowsSpec.divisorCount
abbrev divisorSum := CountRowsSpec.divisorSum
abbrev eulerTotient := CountRowsSpec.eulerTotient
abbrev liouvillePhase := CountRowsSpec.liouvillePhase

theorem liouvillePhase_eq_liouville (n : ℕ) (hn : 0 < n) :
    (liouvillePhase n : ℂ) = (ArithmeticFunction.liouville n : ℂ) := by
  have hcount : ArithmeticFunction.cardFactors n = bigOmega n :=
    ArithmeticFunction.cardFactors_eq_sum_factorization
  rw [ArithmeticFunction.liouville_apply hn.ne', hcount]
  simp [CountRowsSpec.liouvillePhase, liouvillePhase, bigOmega]

theorem liouvillePhase_completelyMultiplicative :
    CoreSpec.IsCompletelyMultiplicative liouvillePhase := by
  constructor
  · simp [liouvillePhase, CountRowsSpec.liouvillePhase, CountingFunctionsSpec.bigOmega]
  · intro m n hm hn
    change (-1 : Circle) ^ bigOmega (m * n) = (-1 : Circle) ^ bigOmega m * (-1 : Circle) ^ bigOmega n
    rw [bigOmega_mul m n hm hn, pow_add]

end

end ArithmeticShiftLaws
