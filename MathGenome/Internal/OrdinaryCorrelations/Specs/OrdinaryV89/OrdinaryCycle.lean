import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ProductDefs

namespace OrdinaryV89.OrdinaryCycleSpec

universe v

/-- The ordinary implication cycle for a fixed one-bounded multiplicative sequence.
The word test restricted to the sequence itself is already equivalent to the
mixed affine test. -/
def ordinaryCycleStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    (E b ↔ O.{v} b) ∧
    (E b ↔ M.{v} b) ∧
    (E b ↔ U b) ∧
    (E b ↔ C b) ∧
    (E b ↔ J.{v} b) ∧
    (E b ↔ N b) ∧
    (E b ↔ WordCancellation b)

end OrdinaryV89.OrdinaryCycleSpec
