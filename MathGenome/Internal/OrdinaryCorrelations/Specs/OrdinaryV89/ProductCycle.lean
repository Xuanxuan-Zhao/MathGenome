import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ProductDefs

namespace OrdinaryV89.ProductCycleSpec

universe u

/-- The mixed affine test implies piecewise orthogonality of each fixed product. -/
def eToJStatement : Prop :=
  ∀ b : ArithmeticSequence, E b → J.{u} b

def jToMStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b → J.{u} b → M.{u} b

def jToEStatement : Prop :=
  ∀ b : ArithmeticSequence, J.{u} b → E b

def nToEStatement : Prop :=
  ∀ b : ArithmeticSequence, N b → E b

/-- The equivalence with (J) in the product orthogonality theorem. -/
def eIffJStatement : Prop :=
  ∀ b : ArithmeticSequence, E b ↔ J.{u} b

end OrdinaryV89.ProductCycleSpec
