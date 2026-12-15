import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrbitDefs

namespace OrdinaryV89.PointPiece.Spec
universe u

/-- Pointwise and piecewise orthogonality are equivalent for every one-bounded
arithmetic sequence, without a multiplicativity assumption. -/
def pointwiseIffPiecewiseStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → (O.{u} b ↔ M.{u} b)

end OrdinaryV89.PointPiece.Spec
