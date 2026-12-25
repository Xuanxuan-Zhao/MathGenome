import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_MatrixForms

namespace Specs.JointGeometry.SmithReduction

/-- Matrices returned by Smith reduction, with the left and right transformations. -/
structure Result (m n : ℕ) where
  diagonal : Matrix (Fin m) (Fin n) ℤ
  left : Matrix (Fin m) (Fin m) ℤ
  right : Matrix (Fin n) (Fin n) ℤ

/-- The output has the specified shape and a certificate over the integers. -/
def Correct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (out : Result m n) : Prop :=
  MatrixForms.smithForm out.diagonal ∧
  out.diagonal = out.left * A * out.right ∧
  MatrixForms.unimodular out.left ∧ MatrixForms.unimodular out.right

/-- Smith reduction applies also to zero matrices and to empty dimensions. -/
def reductionExists : Prop :=
  ∃ reduce : ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℤ → Result m n,
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), Correct A (reduce A)

end Specs.JointGeometry.SmithReduction
