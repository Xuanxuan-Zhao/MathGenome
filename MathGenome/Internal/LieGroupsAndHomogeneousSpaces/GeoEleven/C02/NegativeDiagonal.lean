import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.MatrixExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.NegativeDiagonal
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped ContDiff Manifold Matrix.Norms.Operator

namespace GeoEleven.NegativeDiagonal

open Topology Matrix Specs.GeoEleven.NegativeDiagonal Specs.GeoEleven.MatrixModels

noncomputable section

private abbrev matrixVal := subgroupMatrixValValue (SLValue 2 ℝ)

private def ofDetOne (A : Mat2) (h : A.det = 1) : SL2 :=
  ⟨GeneralLinearGroup.mkOfDetNeZero A (by rw [h]; exact one_ne_zero),
    (GeoEleven.MatrixModels.mem_SL _).2 h⟩

@[simp] private theorem matrixVal_ofDetOne (A : Mat2) (h : A.det = 1) :
    matrixVal (ofDetOne A h) = A := rfl

private theorem matrixVal_embedding : Topology.IsEmbedding matrixVal :=
  GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding _

private def positiveDiagonal (t : ℝ) : Mat2 :=
  diagonal ![Real.exp (t * Real.log 2), (Real.exp (t * Real.log 2))⁻¹]

private def rotation (t : ℝ) : Mat2 :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

private theorem positiveDiagonal_det (t : ℝ) : (positiveDiagonal t).det = 1 := by
  rw [positiveDiagonal, det_diagonal, Fin.prod_univ_two]
  simp [ne_of_gt (Real.exp_pos (t * Real.log 2))]

private theorem rotation_det (t : ℝ) : (rotation t).det = 1 := by
  rw [rotation, det_fin_two_of]
  nlinarith [Real.sin_sq_add_cos_sq t]

private theorem continuous_positiveDiagonal : Continuous positiveDiagonal := by
  apply Continuous.matrix_diagonal
  refine continuous_pi fun i => ?_
  have h : Continuous (fun t : ℝ => Real.exp (t * Real.log 2)) :=
    Real.continuous_exp.comp (continuous_id.mul_const _)
  fin_cases i
  · exact h
  · exact h.inv₀ (fun t => (Real.exp_pos (t * Real.log 2)).ne')

private theorem continuous_rotation : Continuous rotation := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    first | exact Real.continuous_cos | exact Real.continuous_sin.neg | exact Real.continuous_sin

private theorem positiveDiagonal_zero : positiveDiagonal 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [positiveDiagonal, diagonal, Matrix.one_apply]

private theorem rotation_zero : rotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

private theorem rotation_pi_mul_positiveDiagonal_one :
    rotation Real.pi * positiveDiagonal 1 = negativeMatrix := by
  have h : rotation Real.pi = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotation]
  rw [h, neg_mul, one_mul, positiveDiagonal, diagonal_neg]
  congr 1
  funext i
  fin_cases i <;> norm_num [Real.exp_log (show (0 : ℝ) < 2 by norm_num)]

theorem negativeDiagonal_joined : negativeDiagonal_joinedType := by
  let P : ℝ → SL2 := fun t => ofDetOne (positiveDiagonal t) (positiveDiagonal_det t)
  let R : ℝ → SL2 := fun t => ofDetOne (rotation t) (rotation_det t)
  have hP : Continuous P := matrixVal_embedding.continuous_iff.mpr continuous_positiveDiagonal
  have hR : Continuous R := matrixVal_embedding.continuous_iff.mpr continuous_rotation
  have hP₀ : P 0 = 1 := matrixVal_embedding.injective (by simpa [P] using positiveDiagonal_zero)
  have hR₀ : R 0 = 1 := matrixVal_embedding.injective (by simpa [R] using rotation_zero)
  refine ⟨R Real.pi * P 1, ?_, ?_⟩
  · simpa [P, R] using rotation_pi_mul_positiveDiagonal_one
  · have first : Joined 1 (P 1) := ⟨{
      toFun := fun t => P t
      continuous_toFun := hP.comp continuous_subtype_val
      source' := hP₀
      target' := rfl }⟩
    have second : Joined (P 1) (R Real.pi * P 1) := ⟨{
      toFun := fun t => R (Real.pi * t) * P 1
      continuous_toFun := by
        apply matrixVal_embedding.continuous_iff.mpr
        have h : Continuous (fun t : unitInterval =>
            rotation (Real.pi * (t : ℝ)) * positiveDiagonal 1) :=
          (continuous_rotation.comp (continuous_const.mul continuous_subtype_val)).mul continuous_const
        simpa only [Function.comp_def, map_mul, P, R, matrixVal_ofDetOne] using h
      source' := by simp [hR₀]
      target' := by simp }⟩
    exact first.trans second

theorem matrixExp_ne_negativeDiagonal : matrixExp_ne_negativeDiagonalType := by
  intro X h
  have hcomm : Commute X negativeMatrix := h ▸ (Commute.refl X).exp_right
  have hoff (i j : Fin 2) (hij : i ≠ j) : X i j = 0 := by
    have he := congrArg (fun A : Mat2 => A i j) hcomm.eq
    simp only [negativeMatrix, mul_diagonal, diagonal_mul] at he
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  have hdiag : diagonal (fun i => X i i) = X := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [diagonal_apply_ne _ hij, hoff i j hij]
  have hentry := congrArg (fun A : Mat2 => A 0 0) h
  rw [← hdiag, exp_diagonal] at hentry
  simp only [diagonal_apply_eq, negativeMatrix, Matrix.cons_val_zero, Pi.coe_exp,
    ← Real.exp_eq_exp_ℝ] at hentry
  linarith [Real.exp_pos (X 0 0)]

theorem specialLinear_exp_misses_negativeDiagonal : specialLinear_exp_misses_negativeDiagonalType := by
  obtain ⟨c, hGeometry, hExp⟩ := GeoEleven.MatrixExp.specialLinearExp 2 ℝ (by decide)
  let := c
  obtain ⟨A, hA, hJoined⟩ := negativeDiagonal_joined
  refine ⟨c, hGeometry, A, hA, pathComponent_subset_component 1 hJoined, ?_⟩
  rintro ⟨X, hX⟩
  exact matrixExp_ne_negativeDiagonal _ ((hExp X).1.symm.trans ((congrArg matrixVal hX).trans hA))

end
end GeoEleven.NegativeDiagonal
