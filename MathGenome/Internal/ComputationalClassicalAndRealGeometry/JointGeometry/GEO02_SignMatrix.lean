import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_SignMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace JointGeometry.SignMatrix

open scoped BigOperators Matrix

abbrev ExponentVector := Specs.ExponentVector
abbrev SignVector := Specs.SignVector

abbrev signValue := Specs.signValue
abbrev singleMatrix := Specs.singleMatrix
abbrev singleInverse := Specs.singleInverse
abbrev matrix := Specs.matrix
abbrev inverse := Specs.inverse
abbrev powerSums := @Specs.powerSums
abbrev recover := @Specs.recover

/-- The three codes identify the signs uniquely. -/
theorem signValue_codes (z : ℤ) :
    (z = -1 ∨ z = 0 ∨ z = 1) ↔ ∃! j : Fin 3, signValue j = z := by
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl, by intro j hj; fin_cases j <;> first | decide | norm_num [Specs.signValue] at hj⟩
    · exact ⟨1, rfl, by intro j hj; fin_cases j <;> first | decide | norm_num [Specs.signValue] at hj⟩
    · exact ⟨2, rfl, by intro j hj; fin_cases j <;> first | decide | norm_num [Specs.signValue] at hj⟩
  · rintro ⟨j, rfl, _⟩
    fin_cases j <;> decide

theorem singleMatrix_det : singleMatrix.det = 2 := by
  rw [Matrix.det_fin_three]
  norm_num [Specs.singleMatrix, Specs.signValue]

private theorem singleInverse_mul_singleMatrix : singleInverse * singleMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Specs.singleMatrix, Specs.signValue, Specs.singleInverse]

private theorem singleMatrix_mul_singleInverse : singleMatrix * singleInverse = 1 := by
  have hdet : IsUnit singleMatrix.det := by
    rw [singleMatrix_det]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  rw [← Matrix.inv_eq_left_inv singleInverse_mul_singleMatrix]
  exact Matrix.mul_nonsing_inv _ hdet

/-- Multiplying the matrices indexed by tuples separates into coordinate sums. -/
private theorem product_matrix_mul {s : ℕ}
    (A B : Matrix (Fin 3) (Fin 3) ℚ) (h : A * B = 1) :
    Matrix.of (fun x y : Fin s → Fin 3 => ∏ i, A (x i) (y i)) *
      Matrix.of (fun y z : Fin s → Fin 3 => ∏ i, B (y i) (z i)) =
      (1 : Matrix (Fin s → Fin 3) (Fin s → Fin 3) ℚ) := by
  ext x z
  calc
    _ = ∑ y : Fin s → Fin 3, ∏ i, A (x i) (y i) * B (y i) (z i) := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.prod_mul_distrib]
    _ = ∏ i, (A * B) (x i) (z i) := by
      simpa only [Matrix.mul_apply] using
        (Fintype.prod_sum fun (i : Fin s) (j : Fin 3) => A (x i) j * B j (z i)).symm
    _ = _ := by
      rw [h]
      by_cases hxz : x = z
      · subst z
        simp
      · have hi : ∃ i, x i ≠ z i := by
          by_contra! heq
          exact hxz (funext heq)
        obtain ⟨i, hi⟩ := hi
        have hz : (1 : Matrix (Fin 3) (Fin 3) ℚ) (x i) (z i) = 0 :=
          Matrix.one_apply_ne hi
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
        exact (Matrix.one_apply_ne hxz).symm

theorem inverse_mul_matrix (s : ℕ) :
    inverse s * matrix s = (1 : Matrix (SignVector s) (SignVector s) ℚ) :=
  product_matrix_mul _ _ singleInverse_mul_singleMatrix

theorem matrix_mul_inverse (s : ℕ) :
    matrix s * inverse s = (1 : Matrix (ExponentVector s) (ExponentVector s) ℚ) :=
  product_matrix_mul _ _ singleMatrix_mul_singleInverse

theorem recover_integerWeights (s : ℕ) (n : SignVector s → ℤ) (σ : SignVector s) :
    recover (fun e => ∑ τ, n τ * ∏ i, signValue (τ i) ^ (e i : ℕ)) σ = (n σ : ℚ) := by
  let v : SignVector s → ℚ := fun τ => n τ
  have hquery (e : ExponentVector s) :
      ((∑ τ, n τ * ∏ i, signValue (τ i) ^ (e i : ℕ) : ℤ) : ℚ) =
        (matrix s *ᵥ v) e := by
    push_cast
    simp only [v, Matrix.mulVec, dotProduct, Specs.matrix, Specs.singleMatrix, mul_comm]
  simp only [Specs.recover, hquery]
  change (inverse s *ᵥ (matrix s *ᵥ v)) σ = v σ
  rw [Matrix.mulVec_mulVec, inverse_mul_matrix, Matrix.one_mulVec]

private theorem sum_multiset_eq_sum_count {α : Type*} [Fintype α] [DecidableEq α]
    (m : Multiset α) (f : α → ℤ) :
    (m.map f).sum = ∑ a, (m.count a : ℤ) * f a := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons b m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons, Nat.cast_add,
      add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp [apply_ite, ite_mul]

theorem recover_multiplicities (s : ℕ) (m : Multiset (SignVector s)) (σ : SignVector s) :
    recover (powerSums m) σ = (m.count σ : ℚ) := by
  have hquery (e : ExponentVector s) :
      powerSums m e = ∑ τ, (m.count τ : ℤ) * ∏ i, signValue (τ i) ^ (e i : ℕ) :=
    sum_multiset_eq_sum_count m _
  rw [funext hquery]
  simpa only [Int.cast_natCast] using
    recover_integerWeights s (fun τ => (m.count τ : ℤ)) σ

end JointGeometry.SignMatrix
