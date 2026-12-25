import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_ValidateInput

namespace Specs.JointGeometry.ReplacementReduction

open BinaryModel

/-- Print both signed terms of each difference, including when their values cancel. -/
def printInput (b : ReplacementInput) : IdealInput :=
  ⟨b.arity, b.rules.map fun (u, v) => difference u v, difference b.left b.right⟩

def SparsePrintTime : Prop :=
  ∀ d : ℕ, ∃ f : Bits → Bits, PolyTimeComputable f ∧ f [] = [] ∧
    ∀ b : ReplacementInput, b.HasBoundedSides d →
      f (withUnaryArity b) = encodeIdeal (printInput b)

end Specs.JointGeometry.ReplacementReduction
