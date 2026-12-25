import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PlaneOrder
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Algebra.Field.Rat

namespace JointGeometry.PlaneFormSpec

universe u v

/-- For a finite projective plane of order q, the identity form in dimension
v - 1 is rationally isometric to its scaling by q, where v = q² + q + 1. -/
def reducedForm : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) [Finite P.Point] [Finite P.Line]
    (q : ℕ), PlaneOrderSpec.hasOrderValue P q →
    (QuadraticMap.weightedSumSquares ℚ (fun _ : Fin (q ^ 2 + q) => (1 : ℚ))).Equivalent
      (QuadraticMap.weightedSumSquares ℚ (fun _ : Fin (q ^ 2 + q) => (q : ℚ)))

end JointGeometry.PlaneFormSpec
