import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SignsApplication
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.A2Inverse
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.E3Separate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SignsAndCounts
namespace ArithmeticShiftLaws

open SignsAndCountsSpec SignsApplicationSpec

theorem signsAndCountsApplication_conditional (law : signsAndCountsLawStatement) :
    signsAndCountsApplicationStatement :=
  law A2Inverse.phaseInverse E3Separate.separation

theorem signsPairShiftApplication_conditional (law : signsPairShiftLawStatement) :
    signsPairShiftApplicationStatement :=
  law A2Inverse.phaseInverse E3Separate.separation

theorem signsPairEntropyApplication_conditional (law : signsPairEntropyStatement) :
    signsPairEntropyApplicationStatement :=
  law

end ArithmeticShiftLaws

theorem _root_.«ArithmeticShiftLaws».«signsAndCountsApplication» : _root_.«ArithmeticShiftLaws».«SignsApplicationSpec».«signsAndCountsApplicationStatement» :=
  @_root_.«ArithmeticShiftLaws».«signsAndCountsApplication_conditional» (@_root_.«ArithmeticShiftLaws».«signsAndCountsLaw»)
theorem _root_.«ArithmeticShiftLaws».«signsPairEntropyApplication» : _root_.«ArithmeticShiftLaws».«SignsApplicationSpec».«signsPairEntropyApplicationStatement» :=
  @_root_.«ArithmeticShiftLaws».«signsPairEntropyApplication_conditional» (@_root_.«ArithmeticShiftLaws».«signsPairEntropy»)
theorem _root_.«ArithmeticShiftLaws».«signsPairShiftApplication» : _root_.«ArithmeticShiftLaws».«SignsApplicationSpec».«signsPairShiftApplicationStatement» :=
  @_root_.«ArithmeticShiftLaws».«signsPairShiftApplication_conditional» (@_root_.«ArithmeticShiftLaws».«signsPairShiftLaw»)
