import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Blocks
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineBlockMixed

namespace ShiftLimits.Coding.Blocks

/-- The mixed cube average is bounded by the full-block norms and the relative tail length. -/
theorem norm_blockMixed_le : BlocksSpec.blockMixedStatement :=
  OrdinaryV89.AffineBlockMixed.norm_blockMixed_le

end ShiftLimits.Coding.Blocks
