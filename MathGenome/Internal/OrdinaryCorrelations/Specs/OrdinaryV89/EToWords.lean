import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ProductDefs

namespace OrdinaryV89.EToWordsSpec

/-- The mixed affine correlation condition implies the word test for every
fixed affine product. The word test includes arity one and takes the prefix
limsup before the limit in word length. -/
def eToWordsStatement : Prop :=
  ∀ b : ArithmeticSequence, E b → N b

end OrdinaryV89.EToWordsSpec
