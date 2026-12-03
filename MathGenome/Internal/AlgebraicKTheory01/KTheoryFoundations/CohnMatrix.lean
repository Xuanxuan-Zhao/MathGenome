import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.CohnDegreeObstruction
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.CohnMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! The Cohn matrix fails to be elementary in size two but is elementary in size three. -/

noncomputable section

universe u

namespace KTheoryFoundations

open MvPolynomial
open scoped Matrix

/-- The Cohn matrix in two polynomial variables. -/
abbrev cohnMatrix : Specs.CohnMatrix.CohnMatrixType.{u} := Specs.CohnMatrix.cohnMatrix

private theorem blockGL_mem_of_cohn_entries {R : Type u} [CommRing R] (x y : R)
    (g : FiniteGL R 2) (hg : g.val = !![1 + x * y, x ^ 2; -(y ^ 2), 1 - x * y]) :
    blockGL (show 2 ≤ 3 from by decide) g ∈ FiniteElementarySubgroup R 3 := by
  let U : FiniteGL R 3 :=
    finiteTransvection 0 2 (by decide) x * finiteTransvection 1 2 (by decide) (-y)
  let V : FiniteGL R 3 :=
    finiteTransvection 2 0 (by decide) y * finiteTransvection 2 1 (by decide) x
  let D : FiniteGL R 3 := blockGL (show 2 ≤ 3 from by decide) g
  have hU : U ∈ FiniteElementarySubgroup R 3 :=
    Subgroup.mul_mem _ (finiteTransvection_mem _ _ _ _) (finiteTransvection_mem _ _ _ _)
  have hV : V ∈ FiniteElementarySubgroup R 3 :=
    Subgroup.mul_mem _ (finiteTransvection_mem _ _ _ _) (finiteTransvection_mem _ _ _ _)
  have hUval : U.val = !![1, 0, x; 0, 1, -y; 0, 0, 1] := by
    simp only [U, Units.val_mul, finiteTransvection_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.single_apply]
  have hVval : V.val = !![1, 0, 0; 0, 1, 0; y, x, 1] := by
    simp only [V, Units.val_mul, finiteTransvection_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.single_apply]
  have hDval : D.val = !![1 + x * y, x ^ 2, 0; -(y ^ 2), 1 - x * y, 0; 0, 0, 1] := by
    ext i j
    change (blockGL (by decide : 2 ≤ 3) g).val i j = _
    rw [blockGL_apply, hg]
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  -- Right multiplication by V * U clears the inverses in the commutator.
  have hmul : U * V = D * (V * U) := by
    apply Units.ext
    simp only [Units.val_mul, hUval, hVval, hDval, Matrix.mul_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hcomm : U * V * U⁻¹ * V⁻¹ = D := by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, hmul]
    exact (mul_assoc D V U).symm
  change D ∈ FiniteElementarySubgroup R 3
  rw [← hcomm]
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ hU hV) (Subgroup.inv_mem _ hU))
    (Subgroup.inv_mem _ hV)

/-- The Cohn matrix has determinant one, lies outside E₂, and stabilizes into E₃. -/
theorem cohnMatrix_example : Specs.CohnMatrix.CohnMatrixExample.{u} := by
  intro k _
  have hdet : (cohnMatrix k).det = 1 := by
    simp only [cohnMatrix, Specs.CohnMatrix.cohnMatrix, Matrix.det_fin_two_of]
    ring
  let g : FiniteGL (MvPolynomial (Fin 2) k) 2 :=
    (cohnMatrix k).nonsingInvUnit (hdet.symm ▸ isUnit_one)
  refine ⟨g, rfl, hdet, ?_, ?_⟩
  · intro hg
    exact cohn_firstRow_not_elementary k ⟨g, hg, rfl, rfl⟩
  · exact blockGL_mem_of_cohn_entries (X 0) (X 1) g rfl

end KTheoryFoundations
