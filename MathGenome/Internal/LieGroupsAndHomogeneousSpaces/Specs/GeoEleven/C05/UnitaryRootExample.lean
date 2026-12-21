import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.UnitaryDiagonal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.WeylDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.ClassicalGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Adjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.Complexification
import Mathlib.GroupTheory.Perm.Sign

noncomputable section

open Matrix
open scoped ContDiff Manifold TensorProduct
open Specs.GeoEleven.MatrixModels Specs.GeoEleven.UnitaryDiagonal
open Specs.GeoEleven.WeylDefs

namespace Specs.GeoEleven.C05.UnitaryRootExample

abbrev Coordinates (n : ℕ) := Fin n → Circle

def characterProduct (n : ℕ) (m : Fin n → ℤ) (z : Coordinates n) : Circle :=
  ∏ i, z i ^ m i

def smoothCoordinateCharacters (n : ℕ) : Subgroup (Coordinates n →* Circle) where
  carrier := { f | ContMDiff (ModelWithCorners.pi (fun _ : Fin n => 𝓡 1)) (𝓡 1) ∞ f }
  one_mem' := contMDiff_const
  mul_mem' hf hg := ContMDiff.mul hf hg
  inv_mem' hf := ContMDiff.inv hf

/-- Smoothness on the diagonal torus tested in its product-circle chart. -/
def smoothDiagonalCharacters (n : ℕ) (e : Coordinates n ≃* diagonalTorusValue n) :
    Subgroup (diagonalTorusValue n →* Circle) :=
  (smoothCoordinateCharacters n).comap (e.symm.monoidHomCongrLeft (N := Circle)).toMonoidHom

/-- The integral lattice of smooth characters on the actual diagonal torus. -/
def diagonalCharactersType : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ e : Coordinates n ≃* diagonalTorusValue n,
      Continuous e ∧ Continuous e.symm ∧ (∀ z, (e z).val = diagonalCircleValue n z) ∧
      ∃ c : (Fin n → ℤ) ≃+ Additive ↥(smoothDiagonalCharacters n e),
        ∀ m z, (c m).toMul.val (e z) = characterProduct n m z

attribute [local instance] LieRing.ofAssociativeRing

def complexifiedUnitaryType : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ e : Complexification.space (ClassicalGroups.skewHermitian n) ≃ₗ⁅ℂ⁆ CMatrix n,
      ∀ (z : ℂ) (A : ClassicalGroups.skewHermitian n), e (z ⊗ₜ[ℝ] A) = z • A.val

def diagonalAdjoint (n : ℕ) (z : Coordinates n) (A : CMatrix n) : CMatrix n :=
  subgroupMatrixValValue (UValue n) (diagonalCircleValue n z) * A *
    subgroupMatrixValValue (UValue n) ((diagonalCircleValue n z)⁻¹)

open scoped Matrix.Norms.Operator in
set_option backward.isDefEq.respectTransparency false in
/-- The tangent complexification is identified by the matrix differential,
and the complexified adjoint action is matrix conjugation in this identification. -/
def unitaryAdjointModelType : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    letI : StarModule ℝ (CMatrix n) := IsometryMatrices.realStarModule ℂ _
    let V := IsometryMatrices.IsometryModel (CMatrix n)
    ∃ c : ChartedSpace V (UValue n),
      letI := c
      ∃ h : LieGroup 𝓘(ℝ, V) ∞ (UValue n),
        letI := h
        let L := GroupLieAlgebra 𝓘(ℝ, V) (UValue n)
        letI := TangentLie.tangentLieRingValue (E := V) (G := UValue n)
        letI := TangentLie.tangentLieAlgebraValue (E := V) (G := UValue n)
        ∃ e : Complexification.space L ≃ₗ⁅ℂ⁆ CMatrix n,
          (∀ (a : ℂ) (X : L), e (a ⊗ₜ[ℝ] X) =
            a • (show CMatrix n from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, CMatrix n)
              (subgroupMatrixValValue (UValue n) : UValue n → CMatrix n) 1 X)) ∧
          (∀ (z : Coordinates n) (a : ℂ) (X : L),
            e (a ⊗ₜ[ℝ] Adjoint.adjointLinearValue (E := V) (diagonalCircleValue n z) X) =
              diagonalAdjoint n z (e (a ⊗ₜ[ℝ] X)))

def rootRatio {n : ℕ} (i j : Fin n) (z : Coordinates n) : Circle := z i / z j

/-- The nontrivial simultaneous eigencharacters are exactly the off-diagonal ratios. -/
def diagonalAdjointRootsType : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ (i j : Fin n) z, diagonalAdjoint n z (single i j 1) =
      (rootRatio i j z : ℂ) • single i j 1) ∧
    (∀ χ : Coordinates n → Circle,
      (χ ≠ 1 ∧ ∃ A : CMatrix n, A ≠ 0 ∧ ∀ z, diagonalAdjoint n z A = (χ z : ℂ) • A) ↔
        ∃ i j : Fin n, i ≠ j ∧ χ = rootRatio i j)

def corootCoordinates {n : ℕ} (i j : Fin n) (w : Circle) (k : Fin n) : Circle :=
  if k = i then w else if k = j then w⁻¹ else 1

def pairEmbedding {n : ℕ} (i j : Fin n) (h : i ≠ j) : Fin 2 ↪ Fin n where
  toFun k := if k = 0 then i else j
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

def pairBlock {n : ℕ} (p : Fin 2 ↪ Fin n) (A : CMatrix 2) (B : CMatrix n) : Prop :=
  (∀ a b, B (p a) (p b) = A a b) ∧
  ∀ a b, a ∉ Set.range p ∨ b ∉ Set.range p → B a b = (1 : CMatrix n) a b

def signedReflectionMatrix : CMatrix 2 := !![0, -1; 1, 0]

def diagonalSU2Matrix (w : Circle) : CMatrix 2 :=
  diagonal (fun k : Fin 2 => if k = 0 then (w : ℂ) else (↑(w⁻¹) : ℂ))

/-- The coordinate block, its diagonal circle, and its signed reflection. -/
def realizesRankOneBlock {n : ℕ} (i j : Fin n) (h : i ≠ j)
    (φ : SUValue 2 →* UValue n) : Prop :=
  (∀ A, pairBlock (pairEmbedding i j h)
    (subgroupMatrixValValue (SUValue 2) A) (subgroupMatrixValValue (UValue n) (φ A))) ∧
  (∀ w : Circle, ∃ A : SUValue 2,
    subgroupMatrixValValue (SUValue 2) A = diagonalSU2Matrix w ∧
    φ A = diagonalCircleValue n (corootCoordinates i j w)) ∧
  (∃ S : SUValue 2, subgroupMatrixValValue (SUValue 2) S = signedReflectionMatrix ∧
    ∀ z : Coordinates n, φ S * diagonalCircleValue n z * (φ S)⁻¹ =
      diagonalCircleValue n (z ∘ Equiv.swap i j))

def rankOneBlocksType : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (i j : Fin n) (h : i ≠ j),
    ∃ φ : SUValue 2 →* UValue n, realizesRankOneBlock i j h φ

open scoped Matrix.Norms.Operator in
set_option backward.isDefEq.respectTransparency false in
def rankOneSmoothType : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    letI : StarModule ℝ (CMatrix n) := IsometryMatrices.realStarModule ℂ _
    letI : StarModule ℝ (CMatrix 2) := IsometryMatrices.realStarModule ℂ _
    let V := IsometryMatrices.IsometryModel (CMatrix n)
    let V₂ := IsometryMatrices.IsometryModel (CMatrix 2)
    let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V₂ - 1))
    ∃ c : ChartedSpace V (UValue n), ∃ d : ChartedSpace E (SUValue 2),
      letI := c
      letI := d
      LieGroup 𝓘(ℝ, V) ∞ (UValue n) ∧ LieGroup 𝓘(ℝ, E) ∞ (SUValue 2) ∧
      GeoEleven.SmoothEmbedding 𝓘(ℝ, V) 𝓘(ℝ, CMatrix n)
        (subgroupMatrixValValue (UValue n) : UValue n → CMatrix n) ∧
      GeoEleven.SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, CMatrix 2)
        (subgroupMatrixValValue (SUValue 2) : SUValue 2 → CMatrix 2) ∧
      (∀ (i j : Fin n) (h : i ≠ j), ∃ φ : SUValue 2 →* UValue n,
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ φ ∧
        realizesRankOneBlock i j h φ)

def rootCorootCoordinatesType : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (i j : Fin n), i ≠ j →
    (∃ c : Circle →* Coordinates n,
      ContMDiff (𝓡 1) (ModelWithCorners.pi (fun _ : Fin n => 𝓡 1)) ∞ c ∧
      ∀ w, c w = corootCoordinates i j w) ∧
    (∀ z, rootRatio i j z = characterProduct n (Pi.single i 1 - Pi.single j 1) z) ∧
    (∀ (m : Fin n → ℤ) (w : Circle),
      characterProduct n m (corootCoordinates i j w) = w ^ (m i - m j)) ∧
    (∀ w : Circle, rootRatio i j (corootCoordinates i j w) = w ^ (2 : ℤ))

def latticeReflectionsType : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (i j : Fin n), i ≠ j → ∀ m : Fin n → ℤ,
    m - (m i - m j) • (Pi.single i 1 - Pi.single j 1) = m ∘ Equiv.swap i j

def diagonalWeylType : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ (hT : TorusDefs.IsTorusValue (diagonalTorusValue n))
      (e : Coordinates n ≃* diagonalTorusValue n)
      (w : WeylGroupValue (diagonalTorusValue n) ≃* Equiv.Perm (Fin n)),
      (∀ z, (e z : UValue n) = diagonalCircleValue n z) ∧
      (∀ a z, weylTorusActionValue hT a (e z) = e (z ∘ (w a).symm)) ∧
      (∀ a m z, characterProduct n m (e.symm (weylTorusActionValue hT a⁻¹ (e z))) =
        characterProduct n (m ∘ (w a).symm) z) ∧
      (n = 1 → Subsingleton (WeylGroupValue (diagonalTorusValue n))) ∧
      (∀ (i j : Fin n) (h : i ≠ j),
        ∃ g : Subgroup.normalizer (diagonalTorusValue n : Set (UValue n)),
          pairBlock (pairEmbedding i j h) signedReflectionMatrix
            (subgroupMatrixValValue (UValue n) g.val) ∧
          w (weylGroupMkValue (diagonalTorusValue n) g) = Equiv.swap i j) ∧
      Subgroup.closure {a | (w a).IsSwap} = ⊤

end Specs.GeoEleven.C05.UnitaryRootExample
