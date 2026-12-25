import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Shared specifications for the integer matrix forms in GEO02-C05-08. -/

namespace Specs.JointGeometry.MatrixForms

abbrev RowHermiteFormType := {m n : ℕ} → Matrix (Fin m) (Fin n) ℤ → Prop

/-- The first `r` rows have positive leading pivots, and the remaining rows vanish.
The entries above each pivot are reduced modulo that pivot. -/
def rowHermiteForm {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ (r : Fin (m + 1)) (pivot : Fin r.val → Fin n),
    let row : Fin r.val → Fin m := Fin.castLE (Nat.le_of_lt_succ r.isLt)
    (∀ i j, i < j → pivot i < pivot j) ∧
    (∀ i, 0 < H (row i) (pivot i)) ∧
    (∀ i j, j < pivot i → H (row i) j = 0) ∧
    (∀ (i : Fin m) j, r.val ≤ i.val → H i j = 0) ∧
    (∀ i k, row i < k → H k (pivot i) = 0) ∧
    (∀ i k, k < row i → 0 ≤ H k (pivot i) ∧ H k (pivot i) < H (row i) (pivot i))

abbrev SmithFormType := {m n : ℕ} → Matrix (Fin m) (Fin n) ℤ → Prop

/-- An initial segment of the diagonal is positive and forms a divisibility chain.
All other entries are zero. Row and column indices are compared by position. -/
def smithForm {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ r : Fin (min m n + 1),
    let diag : Fin (min m n) → ℤ :=
      fun i => D (Fin.castLE (Nat.min_le_left m n) i) (Fin.castLE (Nat.min_le_right m n) i)
    (∀ i, i.val < r.val → 0 < diag i) ∧
    (∀ i j, i.val + 1 = j.val → j.val < r.val → diag i ∣ diag j) ∧
    (∀ i j, (i.val ≠ j.val ∨ r.val ≤ i.val) → D i j = 0)

abbrev UnimodularType := {n : ℕ} → Matrix (Fin n) (Fin n) ℤ → Prop

/-- A square integer transformation has a two-sided inverse over the integers. -/
def unimodular {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ V : Matrix (Fin n) (Fin n) ℤ, U * V = 1 ∧ V * U = 1

/-- The determinant condition gives an equivalent certificate. -/
def unimodularIffDet : Prop :=
  ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ),
    unimodular U ↔ U.det = 1 ∨ U.det = -1

end Specs.JointGeometry.MatrixForms
