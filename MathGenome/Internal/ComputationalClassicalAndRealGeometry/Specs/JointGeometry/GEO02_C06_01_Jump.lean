import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_IndexDefs

namespace Specs.JointGeometry.GEO02_C06_01_Jump

open Polynomial
open Specs.JointGeometry.GEO02_IndexDefs

/-- The left variation minus the right variation of the signed remainder chain
equals the local index at every finite real point. -/
def LocalJump : Prop :=
  ∀ (A B : ℝ[X]) (r : ℝ), B ≠ 0 →
    oneSidedVariation (signedRemainders A B) false (r : EReal) -
      oneSidedVariation (signedRemainders A B) true (r : EReal) =
      localIndex A B r

end Specs.JointGeometry.GEO02_C06_01_Jump
