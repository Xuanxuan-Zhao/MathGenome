import Mathlib.Algebra.Field.Defs
import Mathlib.Basic.Finite.Defs

namespace Specs.TopicsUA.Tame

/-- TC08: every finite division ring has commutative multiplication. -/
def finiteDivisionRingMulComm : Prop :=
  ∀ (D : Type*) [DivisionRing D] [Finite D], ∀ x y : D, x * y = y * x

end Specs.TopicsUA.Tame
