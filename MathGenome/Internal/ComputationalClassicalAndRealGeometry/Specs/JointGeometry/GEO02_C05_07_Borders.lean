import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
The matrix is indexed by the sum of the leading and active index types. For a
stage (k) these can be `Fin (k - 1)` and the remaining indices, using
`finSumFinEquiv` to identify their sum with the indices of the full matrix.
The leading index type may be empty, as at the first Bareiss stage.
-/

namespace JointGeometry.Bareiss

open Matrix

universe u v w

/-- Keep the leading rows and columns and append the selected active rows and columns,
in the order specified by their common index type. -/
def borderedMatrix {R l a b : Type*} (A : Matrix (l ⊕ a) (l ⊕ a) R)
    (rows cols : b → a) : Matrix (l ⊕ b) (l ⊕ b) R :=
  A.submatrix (Sum.elim Sum.inl (Sum.inr ∘ rows)) (Sum.elim Sum.inl (Sum.inr ∘ cols))

/-- The minor obtained by bordering the leading block by active row `i` and column `j`. -/
def borderedMinor {R l a : Type*} [CommRing R] [Fintype l] [DecidableEq l]
    (A : Matrix (l ⊕ a) (l ⊕ a) R) (i j : a) : R :=
  (borderedMatrix A (fun _ : Fin 1 => i) (fun _ => j)).det

namespace Specs

/-- The multiplication identity for the exact Bareiss update. Index `k` is
the current pivot and `i,j` may be any remaining active row and column. -/
def borderedMinorIdentity : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R]
    {l : Type v} [Fintype l] [DecidableEq l] {a : Type w}
    (A : Matrix (l ⊕ a) (l ⊕ a) R) (k i j : a),
    let p := (A.submatrix Sum.inl Sum.inl).det
    p ≠ 0 →
    p * (borderedMatrix A (Fin.cons k (fun _ : Fin 1 => i)) (Fin.cons k (fun _ : Fin 1 => j))).det =
      borderedMinor A k k * borderedMinor A i j -
        borderedMinor A i k * borderedMinor A k j

/-- If the entire active column of bordered minors vanishes, so does the full determinant. -/
def detZeroOfBorderedColumnZero : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R]
    {l : Type v} [Fintype l] [DecidableEq l] {a : Type w} [Fintype a] [DecidableEq a]
    (A : Matrix (l ⊕ a) (l ⊕ a) R) (k : a),
    (A.submatrix Sum.inl Sum.inl).det ≠ 0 →
    (∀ i, borderedMinor A i k = 0) → A.det = 0

end Specs

end JointGeometry.Bareiss
