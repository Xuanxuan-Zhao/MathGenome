import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PlaneOrder

namespace JointGeometry.BruckRyserSpec

universe u v

/-- A finite projective plane of order 1 or 2 modulo 4 has an order
that is a sum of two integer squares. -/
def orderIsSumTwoSquares : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) [Finite P.Point] [Finite P.Line] (q : ℕ),
    PlaneOrderSpec.hasOrderValue P q → (q % 4 = 1 ∨ q % 4 = 2) →
      ∃ a b : ℤ, (q : ℤ) = a ^ 2 + b ^ 2

/-- No finite projective plane has order six. -/
def noOrderSix : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) [Finite P.Point] [Finite P.Line],
    ¬ PlaneOrderSpec.hasOrderValue P 6

end JointGeometry.BruckRyserSpec
