import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.BlockMixed
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineBlockMixed

namespace ComplexShiftLimits.Companion.BlockMixed

/-- The block estimate for a mixed cube with an independent word at each vertex. -/
theorem norm_blockMixed_le : BlockMixedSpec.blockMixedStatement :=
  OrdinaryV89.AffineBlockMixed.norm_blockMixed_le

end ComplexShiftLimits.Companion.BlockMixed
