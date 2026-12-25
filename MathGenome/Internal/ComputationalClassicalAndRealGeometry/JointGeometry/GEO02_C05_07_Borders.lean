import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_07_Borders
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

namespace JointGeometry.Bareiss

open Matrix

private def schurComplement {K l a : Type*} [Field K] [Fintype l] [DecidableEq l]
    (A : Matrix (l ⊕ a) (l ⊕ a) K) [Invertible A.toBlocks₁₁] : Matrix a a K :=
  A.toBlocks₂₂ - A.toBlocks₂₁ * ⅟A.toBlocks₁₁ * A.toBlocks₁₂

private theorem det_borderedMatrix {K l a b : Type*} [Field K]
    [Fintype l] [DecidableEq l] [Fintype b] [DecidableEq b]
    (A : Matrix (l ⊕ a) (l ⊕ a) K) [Invertible A.toBlocks₁₁] (rows cols : b → a) :
    (borderedMatrix A rows cols).det =
      A.toBlocks₁₁.det * ((schurComplement A).submatrix rows cols).det := by
  have blocks : borderedMatrix A rows cols =
      fromBlocks A.toBlocks₁₁ (A.toBlocks₁₂.submatrix id cols)
        (A.toBlocks₂₁.submatrix rows id) (A.toBlocks₂₂.submatrix rows cols) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [blocks, det_fromBlocks₁₁]
  change _ = A.toBlocks₁₁.det * (A.toBlocks₂₂.submatrix rows cols -
    (A.toBlocks₂₁ * ⅟A.toBlocks₁₁ * A.toBlocks₁₂).submatrix rows cols).det
  rw [submatrix_mul _ _ rows id cols Function.bijective_id,
    submatrix_mul _ _ rows id id Function.bijective_id, submatrix_id_id]

private theorem borderedMinor_eq_schur {K l a : Type*} [Field K] [Fintype l] [DecidableEq l]
    (A : Matrix (l ⊕ a) (l ⊕ a) K) [Invertible A.toBlocks₁₁] (i j : a) :
    borderedMinor A i j = A.toBlocks₁₁.det * schurComplement A i j := by
  rw [borderedMinor, det_borderedMatrix, det_fin_one]
  rfl

private theorem map_borderedMatrix_det {R S l a b : Type*} [CommRing R] [CommRing S]
    [Fintype l] [DecidableEq l] [Fintype b] [DecidableEq b]
    (f : R →+* S) (A : Matrix (l ⊕ a) (l ⊕ a) R) (rows cols : b → a) :
    f (borderedMatrix A rows cols).det = (borderedMatrix (A.map f) rows cols).det :=
  f.map_det _

private theorem map_borderedMinor {R S l a : Type*} [CommRing R] [CommRing S]
    [Fintype l] [DecidableEq l] (f : R →+* S) (A : Matrix (l ⊕ a) (l ⊕ a) R) (i j : a) :
    f (borderedMinor A i j) = borderedMinor (A.map f) i j :=
  map_borderedMatrix_det f A _ _

/-- The Bareiss numerator is the previous pivot times the double-bordered minor. -/
theorem borderedMinor_identity : Specs.borderedMinorIdentity := by
  intro R _ _ l _ _ a A k i j p hp
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have hpMap : f p = (A.map f).toBlocks₁₁.det := f.map_det _
  have hp' : (A.map f).toBlocks₁₁.det ≠ 0 :=
    hpMap ▸ (map_ne_zero_iff f hf).2 hp
  let _ : Invertible (A.map f).toBlocks₁₁ :=
    (A.map f).toBlocks₁₁.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hp')
  apply hf
  simp only [map_mul, map_sub, map_borderedMatrix_det, map_borderedMinor]
  rw [hpMap, det_borderedMatrix, det_fin_two]
  simp only [borderedMinor_eq_schur, submatrix_apply, Fin.cons_zero, Fin.cons_one]
  ring

/-- A zero pivot column in the bordered minors forces the determinant to vanish. -/
theorem det_zero_of_borderedColumn_zero : Specs.detZeroOfBorderedColumnZero := by
  intro R _ _ l _ _ a _ _ A k hp hcol
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  let M := A.map f
  have hp' : M.toBlocks₁₁.det ≠ 0 := by
    rw [show M.toBlocks₁₁.det = f (A.submatrix Sum.inl Sum.inl).det from (f.map_det _).symm]
    exact (map_ne_zero_iff f hf).2 hp
  let _ : Invertible M.toBlocks₁₁ :=
    M.toBlocks₁₁.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hp')
  have hschur : ∀ i, schurComplement M i k = 0 := by
    intro i
    have hm : borderedMinor M i k = 0 := by
      rw [← map_borderedMinor f A, hcol i, map_zero]
    rw [borderedMinor_eq_schur] at hm
    exact (mul_eq_zero.mp hm).resolve_left hp'
  have hfull : borderedMatrix M id id = M := by
    ext i j
    cases i <;> cases j <;> rfl
  have hdet : M.det = M.toBlocks₁₁.det * (schurComplement M).det := by
    simpa only [hfull, submatrix_id_id] using det_borderedMatrix M id id
  apply hf
  rw [map_zero, f.map_det]
  change M.det = 0
  rw [hdet, det_eq_zero_of_column_eq_zero k hschur, mul_zero]

end JointGeometry.Bareiss
