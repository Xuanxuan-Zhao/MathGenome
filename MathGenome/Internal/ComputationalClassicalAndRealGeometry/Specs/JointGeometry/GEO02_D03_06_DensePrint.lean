import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_ValidateInput

namespace Specs.JointGeometry.ReplacementReduction

open BinaryModel

def DensePrintTime : Prop :=
  ∀ d : ℕ, ∃ print : Bits → Bits,
    PolyTimeComputable print ∧ print [] = [] ∧
    ∀ b : ReplacementInput, b.HasBoundedSides d →
      print (withUnaryArity b) =
        denseEncode b.arity
          (b.rules.map fun (u, v) => denseCoefficients (max d 1) (difference u v))
          (denseCoefficients (max d 1) (difference b.left b.right))

end Specs.JointGeometry.ReplacementReduction
