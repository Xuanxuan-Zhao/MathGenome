import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

open Matrix Topology

namespace GeoEleven.MatrixModels

/-- Invertible matrices, with the standard topology on units. -/
abbrev «GL» (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] :=
  (Matrix (Fin n) (Fin n) 𝕜)ˣ

def matrixVal (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    «GL» n 𝕜 →* Matrix (Fin n) (Fin n) 𝕜 :=
  Units.coeHom _

/-- The determinant-one subgroup. -/
def SL (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] : Subgroup («GL» n 𝕜) :=
  (Units.map Matrix.detMonoidHom).ker

/-- The unitary subgroup, including the real orthogonal case. -/
def isometrySubgroup (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] :
    Subgroup («GL» n 𝕜) :=
  unitarySubgroup («GL» n 𝕜)

/-- The determinant-one subgroup of the isometry group. -/
def specialIsometrySubgroup (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] :
    Subgroup («GL» n 𝕜) :=
  isometrySubgroup n 𝕜 ⊓ SL n 𝕜

abbrev O (n : ℕ) := isometrySubgroup n ℝ
abbrev SO (n : ℕ) := specialIsometrySubgroup n ℝ
abbrev U (n : ℕ) := isometrySubgroup n ℂ
abbrev SU (n : ℕ) := specialIsometrySubgroup n ℂ

def subgroupMatrixVal {n : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Subgroup («GL» n 𝕜)) : H →* Matrix (Fin n) (Fin n) 𝕜 :=
  (matrixVal n 𝕜).comp H.subtype

def specialIsometryToIsometry (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] :
    specialIsometrySubgroup n 𝕜 →* isometrySubgroup n 𝕜 :=
  Subgroup.inclusion inf_le_left

def specialIsometryToSL (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] :
    specialIsometrySubgroup n 𝕜 →* SL n 𝕜 :=
  Subgroup.inclusion inf_le_right

/-- The endomorphism with the given matrix in the chosen basis, over real scalars. -/
noncomputable def matrixToEnd {n : ℕ} {𝕜 V : Type*} [RCLike 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V]
    (b : Module.Basis (Fin n) 𝕜 V) :
    Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[ℝ] (V →ₗ[𝕜] V) :=
  (Matrix.toLinAlgEquiv b).toLinearEquiv.restrictScalars ℝ

noncomputable def orthonormalMatrixToEnd {n : ℕ} {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V]
    (b : OrthonormalBasis (Fin n) 𝕜 V) :
    Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[ℝ] (V →ₗ[𝕜] V) :=
  matrixToEnd b.toBasis

theorem matrixVal_range (n : ℕ) (𝕜 : Type*) [Field 𝕜] :
    Set.range (matrixVal n 𝕜) = {A | A.det ≠ 0} := by
  ext A
  change IsUnit A ↔ A.det ≠ 0
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

@[simp]
theorem mem_SL {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] (A : «GL» n 𝕜) :
    A ∈ SL n 𝕜 ↔ (matrixVal n 𝕜 A).det = 1 := by
  change Units.map Matrix.detMonoidHom A = 1 ↔ _
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

@[simp]
theorem mem_isometrySubgroup {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A : «GL» n 𝕜) : A ∈ isometrySubgroup n 𝕜 ↔
      (matrixVal n 𝕜 A)ᴴ * matrixVal n 𝕜 A = 1 := by
  change star A * A = 1 ∧ A * star A = 1 ↔ _
  rw [and_iff_left_of_imp (fun h => mul_eq_one_comm.mp h)]
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

theorem mem_O {n : ℕ} (A : «GL» n ℝ) :
    A ∈ O n ↔ (matrixVal n ℝ A)ᵀ * matrixVal n ℝ A = 1 := by
  rw [O, mem_isometrySubgroup, Matrix.conjTranspose_eq_transpose_of_trivial]

theorem mem_SO {n : ℕ} (A : «GL» n ℝ) :
    A ∈ SO n ↔ (matrixVal n ℝ A)ᵀ * matrixVal n ℝ A = 1 ∧
      (matrixVal n ℝ A).det = 1 := by
  change A ∈ O n ∧ A ∈ SL n ℝ ↔ _
  rw [mem_O, mem_SL]

theorem mem_SU {n : ℕ} (A : «GL» n ℂ) :
    A ∈ SU n ↔ (matrixVal n ℂ A)ᴴ * matrixVal n ℂ A = 1 ∧
      (matrixVal n ℂ A).det = 1 := by
  change A ∈ U n ∧ A ∈ SL n ℂ ↔ _
  rw [U, mem_isometrySubgroup, mem_SL]

/-- The standard units topology agrees with the topology of the open determinant locus. -/
theorem matrixVal_isOpenEmbedding (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    IsOpenEmbedding (matrixVal n 𝕜) where
  toIsEmbedding := Units.isEmbedding_val_mk' (f := Inv.inv)
    (fun A hA => (continuousAt_matrix_inv A (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero)).continuousWithinAt)
    (fun A => (Matrix.coe_units_inv A).symm)
  isOpen_range := by
    rw [matrixVal_range]
    exact isOpen_ne_fun continuous_id.matrix_det continuous_const

theorem subgroupMatrixVal_isEmbedding {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Subgroup («GL» n 𝕜)) : IsEmbedding (subgroupMatrixVal H) :=
  (matrixVal_isOpenEmbedding n 𝕜).isEmbedding.comp IsEmbedding.subtypeVal

theorem orthonormalMatrixToEnd_isometry_iff {n : ℕ} {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V]
    (b : OrthonormalBasis (Fin n) 𝕜 V) (A : Matrix (Fin n) (Fin n) 𝕜) :
    Isometry (orthonormalMatrixToEnd b A) ↔ Aᴴ * A = 1 := by
  let : FiniteDimensional 𝕜 V := Module.Finite.of_basis b.toBasis
  let : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  let e := Matrix.toLinAlgEquiv b.toBasis
  change Isometry (e A).toContinuousLinearMap ↔ _
  rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self,
    ← LinearMap.adjoint_toContinuousLinearMap]
  have hAdjoint : (e A).adjoint = e Aᴴ :=
    (Matrix.toLin_conjTranspose b b A).symm
  constructor
  · intro h
    apply e.injective
    rw [map_mul, map_one, ← hAdjoint]
    ext x
    exact DFunLike.congr_fun h x
  · intro h
    rw [hAdjoint]
    ext x
    have hImage := congrArg e h
    rw [map_mul, map_one] at hImage
    exact DFunLike.congr_fun hImage x

end GeoEleven.MatrixModels
