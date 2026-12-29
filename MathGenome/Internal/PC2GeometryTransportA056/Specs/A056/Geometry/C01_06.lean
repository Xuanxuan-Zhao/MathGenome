import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul

universe u v
namespace A056.Geometry.C01_06Spec

def farkas_equality : Prop :=
  ∀ {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ),
    Xor (∃ x : n → ℝ, 0 ≤ x ∧ A.mulVec x = b)
      (∃ y : m → ℝ, 0 ≤ A.transpose.mulVec y ∧ dotProduct b y < 0)

def farkas_inequality : Prop :=
  ∀ {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ),
    Xor (∃ x : n → ℝ, A.mulVec x ≤ b)
      (∃ y : m → ℝ, 0 ≤ y ∧ A.transpose.mulVec y = 0 ∧ dotProduct b y < 0)

end A056.Geometry.C01_06Spec
