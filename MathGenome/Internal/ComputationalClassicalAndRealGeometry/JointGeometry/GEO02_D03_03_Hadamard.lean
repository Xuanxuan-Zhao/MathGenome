import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_03_Hadamard
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators RealInnerProductSpace
open InnerProductSpace

namespace JointGeometry

private theorem det_abs_le_prod_row_norms {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    |A.det| ≤ ∏ i, ‖WithLp.toLp 2 (A i)‖ := by
  let v : Fin r → EuclideanSpace ℝ (Fin r) := fun i => WithLp.toLp 2 (A i)
  let w := gramSchmidt ℝ v
  let B : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => w i j
  -- Each original row is its residual plus a linear combination of earlier residuals.
  let c (i j : Fin r) : ℝ := ⟪w j, v i⟫ / ‖w j‖ ^ 2
  let C : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i j => if j < i then c i j else 0
  have hC : ∀ i j, C i j = if j < i then c i j else 0 := fun _ _ => rfl
  have hdecomp (i : Fin r) :
      v i = w i + ∑ j ∈ Finset.Iio i, c i j • w j := gramSchmidt_def'' ℝ v i
  have hfactor : A = (1 + C) * B := by
    rw [Matrix.add_mul, Matrix.one_mul]
    ext i k
    have hcoord := congrArg (EuclideanSpace.projₗ (𝕜 := ℝ) k) (hdecomp i)
    simp only [map_add, map_sum, map_smul, PiLp.projₗ_apply, smul_eq_mul] at hcoord
    have hrow : A i k = w i k + ∑ j ∈ Finset.Iio i, c i j * w j k := hcoord
    rw [hrow, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    symm
    calc
      ∑ j, C i j * B j k = ∑ j ∈ Finset.Iio i, C i j * B j k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hji : ¬ j < i := by simpa using hj
        simp [hC, hji]
      _ = ∑ j ∈ Finset.Iio i, c i j * w j k := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hC, ite_eq_left (Finset.mem_Iio.mp hj)]
        rfl
  have htri : (1 + C).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    rw [Matrix.add_apply, Matrix.one_apply_ne hij.ne, hC, ite_eq_right (not_lt_of_ge hij.le), add_zero]
  have hdet : A.det = B.det := by
    rw [hfactor, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ htri]
    simp [hC]
  -- The Gram matrix of the residuals is diagonal, even for dependent rows.
  have hgram : B * B.transpose = Matrix.diagonal (fun i => ‖w i‖ ^ 2) := by
    ext i j
    have hentry : (B * B.transpose) i j = ⟪w j, w i⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, star_trivial]
      rfl
    rw [hentry]
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, real_inner_self_eq_norm_sq]
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact gramSchmidt_orthogonal ℝ v (Ne.symm hij)
  have hsq : |B.det| ^ 2 = (∏ i, ‖w i‖) ^ 2 := by
    have h := congrArg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Finset.prod_pow,
      ← pow_two] at h
    simpa only [sq_abs] using h
  have habs : |B.det| = ∏ i, ‖w i‖ :=
    (sq_eq_sq₀ (abs_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg (w i))).mp hsq
  rw [hdet, habs]
  apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg (w i))
  intro i _
  change ‖w i‖ ≤ ‖v i‖
  have horth : ⟪w i, ∑ j ∈ Finset.Iio i, c i j • w j⟫ = 0 := by
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [inner_smul_right, show ⟪w i, w j⟫ = 0 from
      gramSchmidt_orthogonal ℝ v (Finset.mem_Iio.mp hj).ne.symm, mul_zero]
  have hpythag := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (w i) _ horth
  rw [← hdecomp i] at hpythag
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pow_two, pow_two, hpythag]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

/-- Hadamard's bound for the integer matrices used in Cramer's rule. -/
theorem det_abs_le_hadamard (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (H : ℝ)
    (_hr : 0 < r) (hH : 1 ≤ H) (hA : ∀ i j, |(A i j : ℝ)| ≤ H) :
    |(A.det : ℝ)| ≤ (r : ℝ) ^ ((r : ℝ) / 2) * H ^ r := by
  rw [Int.cast_det]
  let B : Matrix (Fin r) (Fin r) ℝ := A.map fun x => (x : ℝ)
  change |B.det| ≤ (r : ℝ) ^ ((r : ℝ) / 2) * H ^ r
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hrow (i : Fin r) : ‖WithLp.toLp 2 (B i)‖ ≤ √(r : ℝ) * H := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hH₀)).mp
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    calc
      ∑ j, (B i j) ^ 2 ≤ ∑ _ : Fin r, H ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs (B i j)]
        exact (sq_le_sq₀ (abs_nonneg _) hH₀).mpr (hA i j)
      _ = (r : ℝ) * H ^ 2 := by simp
  calc
    |B.det| ≤ ∏ i, ‖WithLp.toLp 2 (B i)‖ := det_abs_le_prod_row_norms B
    _ ≤ ∏ _ : Fin r, (√(r : ℝ) * H) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hrow i)
    _ = (r : ℝ) ^ ((r : ℝ) / 2) * H ^ r := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
        Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg r)]
      congr 2
      ring

end JointGeometry
