import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

open Matrix Topology

namespace Specs.GeoEleven.MatrixModels

/-- Invertible matrices, with the standard topology on units. -/
abbrev GLValue (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] :=
  (Matrix (Fin n) (Fin n) 𝕜)ˣ

def GLType.{u} := ∀ (_n : ℕ) (𝕜 : Type u) [CommRing 𝕜], Type u

def matrixValValue (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    GLValue n 𝕜 →* Matrix (Fin n) (Fin n) 𝕜 :=
  Units.coeHom _

def matrixValType.{u} := ∀ (n : ℕ) (𝕜 : Type u) [CommRing 𝕜],
  GLValue n 𝕜 →* Matrix (Fin n) (Fin n) 𝕜

def SLValue (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] : Subgroup (GLValue n 𝕜) :=
  (Units.map Matrix.detMonoidHom).ker

def SLType.{u} := ∀ (n : ℕ) (𝕜 : Type u) [CommRing 𝕜], Subgroup (GLValue n 𝕜)

def isometrySubgroupValue (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] :
    Subgroup (GLValue n 𝕜) :=
  unitarySubgroup (GLValue n 𝕜)

def isometrySubgroupType.{u} :=
  ∀ (n : ℕ) (𝕜 : Type u) [CommRing 𝕜] [StarRing 𝕜], Subgroup (GLValue n 𝕜)

def specialIsometrySubgroupValue (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] :
    Subgroup (GLValue n 𝕜) :=
  isometrySubgroupValue n 𝕜 ⊓ SLValue n 𝕜

def specialIsometrySubgroupType.{u} := isometrySubgroupType.{u}

abbrev OValue (n : ℕ) := isometrySubgroupValue n ℝ
abbrev SOValue (n : ℕ) := specialIsometrySubgroupValue n ℝ
abbrev UValue (n : ℕ) := isometrySubgroupValue n ℂ
abbrev SUValue (n : ℕ) := specialIsometrySubgroupValue n ℂ

def OType := ∀ n : ℕ, Subgroup (GLValue n ℝ)
def SOType := OType
def UType := ∀ n : ℕ, Subgroup (GLValue n ℂ)
def SUType := UType

def subgroupMatrixValValue {n : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : Subgroup (GLValue n 𝕜)) : H →* Matrix (Fin n) (Fin n) 𝕜 :=
  (matrixValValue n 𝕜).comp H.subtype

def subgroupMatrixValType.{u} := ∀ {n : ℕ} {𝕜 : Type u} [CommRing 𝕜]
  (H : Subgroup (GLValue n 𝕜)), H →* Matrix (Fin n) (Fin n) 𝕜

def specialIsometryToIsometryValue (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] :
    specialIsometrySubgroupValue n 𝕜 →* isometrySubgroupValue n 𝕜 :=
  Subgroup.inclusion inf_le_left

def specialIsometryToIsometryType.{u} :=
  ∀ (n : ℕ) (𝕜 : Type u) [CommRing 𝕜] [StarRing 𝕜],
    specialIsometrySubgroupValue n 𝕜 →* isometrySubgroupValue n 𝕜

def specialIsometryToSLValue (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] :
    specialIsometrySubgroupValue n 𝕜 →* SLValue n 𝕜 :=
  Subgroup.inclusion inf_le_right

def specialIsometryToSLType.{u} :=
  ∀ (n : ℕ) (𝕜 : Type u) [CommRing 𝕜] [StarRing 𝕜],
    specialIsometrySubgroupValue n 𝕜 →* SLValue n 𝕜

def matrixVal_rangeType : Prop :=
  ∀ (n : ℕ) (𝕜 : Type*) [Field 𝕜],
    Set.range (matrixValValue n 𝕜) = {A | A.det ≠ 0}

def mem_SLType : Prop :=
  ∀ {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] (A : GLValue n 𝕜),
    A ∈ SLValue n 𝕜 ↔ (matrixValValue n 𝕜 A).det = 1

def mem_isometrySubgroupType : Prop :=
  ∀ {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] (A : GLValue n 𝕜),
    A ∈ isometrySubgroupValue n 𝕜 ↔ (matrixValValue n 𝕜 A)ᴴ * matrixValValue n 𝕜 A = 1

def mem_OType : Prop :=
  ∀ {n : ℕ} (A : GLValue n ℝ),
    A ∈ OValue n ↔ (matrixValValue n ℝ A)ᵀ * matrixValValue n ℝ A = 1

def mem_SOType : Prop :=
  ∀ {n : ℕ} (A : GLValue n ℝ),
    A ∈ SOValue n ↔ (matrixValValue n ℝ A)ᵀ * matrixValValue n ℝ A = 1 ∧
      (matrixValValue n ℝ A).det = 1

def mem_SUType : Prop :=
  ∀ {n : ℕ} (A : GLValue n ℂ),
    A ∈ SUValue n ↔ (matrixValValue n ℂ A)ᴴ * matrixValValue n ℂ A = 1 ∧
      (matrixValValue n ℂ A).det = 1

def matrixVal_isOpenEmbeddingType : Prop :=
  ∀ (n : ℕ) (𝕜 : Type*) [RCLike 𝕜], IsOpenEmbedding (matrixValValue n 𝕜)

def subgroupMatrixVal_isEmbeddingType : Prop :=
  ∀ {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (H : Subgroup (GLValue n 𝕜)),
    IsEmbedding (subgroupMatrixValValue H)

noncomputable def matrixToEndValue {n : ℕ} {𝕜 V : Type*} [RCLike 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V]
    (b : Module.Basis (Fin n) 𝕜 V) :
    Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[ℝ] (V →ₗ[𝕜] V) :=
  (Matrix.toLinAlgEquiv b).toLinearEquiv.restrictScalars ℝ

set_option linter.checkUnivs false in
def matrixToEndType.{u, v} :=
  ∀ {n : ℕ} {𝕜 : Type u} {V : Type v} [RCLike 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V],
    Module.Basis (Fin n) 𝕜 V → (Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[ℝ] (V →ₗ[𝕜] V))

noncomputable def orthonormalMatrixToEndValue {n : ℕ} {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V]
    (b : OrthonormalBasis (Fin n) 𝕜 V) :
    Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[ℝ] (V →ₗ[𝕜] V) :=
  matrixToEndValue b.toBasis

set_option linter.checkUnivs false in
def orthonormalMatrixToEndType.{u, v} :=
  ∀ {n : ℕ} {𝕜 : Type u} {V : Type v} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V],
    OrthonormalBasis (Fin n) 𝕜 V → (Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[ℝ] (V →ₗ[𝕜] V))

def orthonormalMatrixToEnd_isometry_iffType : Prop :=
  ∀ {n : ℕ} {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V]
    (b : OrthonormalBasis (Fin n) 𝕜 V) (A : Matrix (Fin n) (Fin n) 𝕜),
    Isometry (orthonormalMatrixToEndValue b A) ↔ Aᴴ * A = 1

end Specs.GeoEleven.MatrixModels
