import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PlaneForm
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_BinaryReduction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_TwoSquareDescent

namespace JointGeometry.ProjectivePlane

universe u v

/-- The Bruck–Ryser obstruction for a finite projective plane. -/
theorem order_is_sum_two_squares (P : ProjectivePlane.{u, v})
    [Finite P.Point] [Finite P.Line] (q : ℕ) (hOrder : P.HasOrder q)
    (hMod : q % 4 = 1 ∨ q % 4 = 2) :
    ∃ a b : ℤ, (q : ℤ) = a ^ 2 + b ^ 2 := by
  have hPos : 0 < q := by omega
  have hProductMod : (q * (q + 1)) % 4 = 2 := by
    rw [Nat.mul_mod q (q + 1) 4, Nat.add_mod q 1 4]
    rcases hMod with h | h <;> rw [h]
  have hForm := P.reduced_incidence_form q hOrder
  have hDimension : q ^ 2 + q = q * (q + 1) := by
    rw [pow_two, Nat.mul_add, Nat.mul_one]
  rw [hDimension] at hForm
  have hRational := (GEO03_BinaryReduction.binaryReduction q hPos hProductMod hForm).2
  exact GEO03.twoIntegerSquaresOfRationalSquares (q : ℤ) (by exact_mod_cast hPos)
    (by simpa only [Int.cast_natCast] using hRational)

/-- There is no finite projective plane of order six. -/
theorem no_order_six (P : ProjectivePlane.{u, v}) [Finite P.Point] [Finite P.Line] :
    ¬ P.HasOrder 6 := by
  intro hOrder
  exact GEO03.sixNotSumTwoIntegerSquares (P.order_is_sum_two_squares 6 hOrder (by decide))

end JointGeometry.ProjectivePlane
