import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_MatrixForms
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Integer row Hermite and Smith forms and unimodular transformations. -/

namespace JointGeometry.MatrixForms

/-- Row Hermite form with positive leftmost pivots and reduced entries above them. -/
abbrev IsRowHermiteForm {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  Specs.JointGeometry.MatrixForms.rowHermiteForm H

/-- Smith form with a positive divisibility chain followed by zeros. -/
abbrev IsSmithForm {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  Specs.JointGeometry.MatrixForms.smithForm D

/-- Unimodularity over the integers, expressed by a two-sided integer inverse. -/
abbrev IsUnimodular {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  Specs.JointGeometry.MatrixForms.unimodular U

instance {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ) : Decidable (IsRowHermiteForm H) := by
  unfold IsRowHermiteForm Specs.JointGeometry.MatrixForms.rowHermiteForm
  unfold Matrix at H
  infer_instance

instance {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) : Decidable (IsSmithForm D) := by
  unfold IsSmithForm Specs.JointGeometry.MatrixForms.smithForm
  unfold Matrix at D
  infer_instance

theorem isUnimodular_iff_det {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    IsUnimodular U ↔ U.det = 1 ∨ U.det = -1 := by
  constructor
  · rintro ⟨V, hUV, _⟩
    exact Int.isUnit_eq_one_or (Matrix.isUnit_det_of_right_inverse hUV)
  · rintro (h | h)
    · exact ⟨U.adjugate, by simp [Matrix.mul_adjugate, h], by simp [Matrix.adjugate_mul, h]⟩
    · refine ⟨-U.adjugate, ?_, ?_⟩
      · simp [Matrix.mul_adjugate, h]
      · simp [Matrix.adjugate_mul, h]

instance {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) : Decidable (IsUnimodular U) :=
  decidable_of_iff (U.det = 1 ∨ U.det = -1) (isUnimodular_iff_det U).symm

end JointGeometry.MatrixForms
