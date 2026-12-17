import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DBlockMixed
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.BlockMixed

namespace ArithmeticShiftLaws.DBlockMixed

/-- The mixed cube estimate with the base word measured on consecutive short blocks. -/
theorem norm_blockMixed_le : DBlockMixedSpec.blockMixedStatement :=
  ComplexShiftLimits.Companion.BlockMixed.norm_blockMixed_le

end ArithmeticShiftLaws.DBlockMixed
