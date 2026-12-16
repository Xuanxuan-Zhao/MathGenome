import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.ArithmeticCriterion
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.ForwardArithmetic
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.RecoverI
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.RecoverIi
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.MomentInverse
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.MixedIid

import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ForwardArithmetic
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RecoverI
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RecoverIi
namespace ShiftLimits

theorem arithmeticEntropyCriterion_iff_conditional
    (forward : ForwardArithmeticSpec.arithmeticEntropyCriterionOfConditionsStatement)
    (recoverMomentInverse : RecoverISpec.recoverIStatement)
    (recoverRowIndependence : RecoverIiSpec.statement) :
    ArithmeticCriterionSpec.equivalenceStatement := by
  intro α hα
  exact ⟨fun h => ⟨recoverMomentInverse α hα h, recoverRowIndependence α hα h⟩,
    fun h => forward h.1 h.2 α hα⟩

theorem arithmeticEntropyCriterion_conditional
    (forward : ForwardArithmeticSpec.arithmeticEntropyCriterionOfConditionsStatement) :
    ArithmeticCriterionSpec.boundStatement :=
  forward moment_inverse Mixing.MixedIid.iidShiftLimit

theorem arithmeticEntropyLimit_conditional
    (forward : ForwardArithmeticSpec.arithmeticEntropyLimitOfConditionsStatement) :
    ArithmeticCriterionSpec.limitStatement :=
  forward moment_inverse Mixing.MixedIid.iidShiftLimit

end ShiftLimits

theorem _root_.«ShiftLimits».«arithmeticEntropyCriterion» : _root_.«ShiftLimits».«ArithmeticCriterionSpec».«boundStatement» :=
  @_root_.«ShiftLimits».«arithmeticEntropyCriterion_conditional» (@_root_.«ShiftLimits».«arithmeticEntropyCriterion_of_conditions»)
theorem _root_.«ShiftLimits».«arithmeticEntropyCriterion_iff» : _root_.«ShiftLimits».«ArithmeticCriterionSpec».«equivalenceStatement» :=
  @_root_.«ShiftLimits».«arithmeticEntropyCriterion_iff_conditional» (@_root_.«ShiftLimits».«arithmeticEntropyCriterion_of_conditions») (@_root_.«ShiftLimits».«recoverI») (@_root_.«ShiftLimits».«recover_ii»)
theorem _root_.«ShiftLimits».«arithmeticEntropyLimit» : _root_.«ShiftLimits».«ArithmeticCriterionSpec».«limitStatement» :=
  @_root_.«ShiftLimits».«arithmeticEntropyLimit_conditional» (@_root_.«ShiftLimits».«arithmeticEntropyLimit_of_conditions»)
