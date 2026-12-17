import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterLattice
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeBases
import Mathlib.Algebra.Module.Projective

namespace ArithmeticShiftLaws.CharacterLattice

open ComplexShiftLimits (latticeRowMap_apply)
open ComplexShiftLimits.LatticeSpec
open CharacterLatticeSpec
open Module Matrix

theorem basisExists : basisExistsStatement :=
  fun L => ComplexShiftLimits.finiteLatticeBasis L

theorem diagonalReduction : diagonalReductionStatement :=
  fun b => ComplexShiftLimits.latticeDiagonalReduction b

/-- Extend an integer coordinate map by casting its standard matrix entrywise. -/
private noncomputable def extendToReal {m n : ℕ}
    (f : ExponentVector m →ₗ[ℤ] ExponentVector n) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (f.toMatrix'.map (Int.castRingHom ℝ)).toLin'

private theorem extendToReal_comp {l m n : ℕ}
    (f : ExponentVector m →ₗ[ℤ] ExponentVector n)
    (g : ExponentVector l →ₗ[ℤ] ExponentVector m) :
    extendToReal (f.comp g) = (extendToReal f).comp (extendToReal g) := by
  simp only [extendToReal, LinearMap.toMatrix'_comp, Matrix.map_mul, Matrix.toLin'_mul]

private theorem extendToReal_injective {m : ℕ}
    (A : ExponentVector m ≃ₗ[ℤ] ExponentVector m) :
    Function.Injective (extendToReal A.toLinearMap) := by
  have h := extendToReal_comp A.symm.toLinearMap A.toLinearMap
  have hcomp : A.symm.toLinearMap.comp A.toLinearMap = LinearMap.id := by
    ext u i
    exact congrFun (A.symm_apply_apply _) i
  rw [hcomp] at h
  have hid : extendToReal (LinearMap.id : ExponentVector m →ₗ[ℤ] ExponentVector m) =
      LinearMap.id := by
    simp only [extendToReal, LinearMap.toMatrix'_id, ← RingHom.mapMatrix_apply,
      map_one, Matrix.toLin'_one]
  rw [hid] at h
  have hinv : Function.LeftInverse (extendToReal A.symm.toLinearMap)
      (extendToReal A.toLinearMap) :=
    fun u => LinearMap.congr_fun h.symm u
  exact hinv.injective

private theorem extendToReal_latticeRowMap {s m : ℕ}
    {Γ : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ Γ) :
    extendToReal (latticeRowMap b) = (realBasisMatrix b)ᵀ.toLin' := by
  apply Matrix.toLin'.congr_arg
  ext j i
  change ((latticeRowMap b (Pi.single i 1) j : ℤ) : ℝ) = _
  have h : latticeRowMap b (Pi.single i 1) = (b i : ExponentVector s) := by
    rw [latticeRowMap_apply]
    simp [Pi.single_apply, ite_smul]
  rw [h]
  rfl

theorem realBasisRightInverse : realBasisRightInverseStatement := by
  intro s m Γ b
  obtain ⟨hms, c, A, d, hd, hdiag⟩ := diagonalReduction b
  let P : ExponentVector s →ₗ[ℤ] ExponentVector m :=
    (LinearMap.funLeft ℤ ℤ (Fin.castLE hms)).comp c.equivFun.toLinearMap
  let D : Matrix (Fin m) (Fin m) ℤ := Matrix.diagonal d
  have hfactor : P.comp (latticeRowMap b) = D.toLin'.comp A.toLinearMap := by
    apply LinearMap.ext
    intro u
    funext i
    change c.equivFun (latticeRowMap b u) (Fin.castLE hms i) = (D *ᵥ A u) i
    rw [hdiag u, map_sum, Matrix.mulVec_diagonal]
    simp only [LinearEquiv.map_smul, Finset.sum_apply, Pi.smul_apply, Basis.equivFun_self,
      Fin.castLE_inj, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hD : Function.Injective (extendToReal D.toLin') := by
    intro x y hxy
    funext i
    have h := congrFun hxy i
    rw [extendToReal, LinearMap.toMatrix'_toLin', show D = Matrix.diagonal d from rfl,
      Matrix.diagonal_map (map_zero (Int.castRingHom ℝ))] at h
    simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal] at h
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr (ne_of_gt (hd i))) h
  have hinj : Function.Injective (extendToReal (latticeRowMap b)) := by
    have h : (extendToReal P).comp (extendToReal (latticeRowMap b)) =
        (extendToReal D.toLin').comp (extendToReal A.toLinearMap) := by
      rw [← extendToReal_comp, ← extendToReal_comp, hfactor]
    have hcomp : Function.Injective ((extendToReal P).comp (extendToReal (latticeRowMap b))) := by
      rw [h]
      exact hD.comp (extendToReal_injective A)
    intro x y hxy
    exact hcomp (congrArg (extendToReal P) hxy)
  rw [extendToReal_latticeRowMap] at hinj
  have hrows : LinearIndependent ℝ (realBasisMatrix b).row := by
    rw [← Matrix.col_transpose, ← Matrix.mulVec_injective_iff]
    exact hinj
  have hsurj : Function.Surjective (realBasisMatrix b).mulVecLin :=
    hrows.mulVec_surjective
  obtain ⟨S, hS⟩ := (realBasisMatrix b).mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨by simpa using hrows.rank_matrix, S, hS, ?_⟩
  rintro rfl r
  have hr : r = 0 := Subsingleton.elim _ _
  rw [hr, map_zero]

end ArithmeticShiftLaws.CharacterLattice
