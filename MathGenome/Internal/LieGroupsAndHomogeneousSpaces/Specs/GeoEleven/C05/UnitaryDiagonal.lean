import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MatrixModels
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusDefs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Geometry.Manifold.Instances.Sphere

namespace Specs.GeoEleven.UnitaryDiagonal

noncomputable section

open Matrix
open scoped ContDiff Manifold
open Specs.GeoEleven.MatrixModels Specs.GeoEleven.TorusDefs

abbrev CMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def diagonalMatrix (n : ℕ) (z : Fin n → Circle) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨diagonal (fun i => (z i : ℂ)), by
    rw [diagonal_mem_unitary, Unitary.mem_iff_star_mul_self]
    ext i
    change star (z i : ℂ) * (z i : ℂ) = 1
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Circle.normSq_coe]
    norm_num⟩

/-- The product of circles acts diagonally on the standard coordinate lines. -/
def diagonalCircleValue (n : ℕ) : (Fin n → Circle) →* UValue n :=
  unitarySubgroupUnitsEquiv.symm.toMonoidHom.comp
    { toFun := diagonalMatrix n
      map_one' := by
        apply Subtype.ext
        change diagonal (fun _ : Fin n => (1 : ℂ)) = 1
        simp
      map_mul' := fun z w => by
        apply Subtype.ext
        change diagonal (fun i => (↑((z * w) i) : ℂ)) =
          diagonal (fun i => (z i : ℂ)) * diagonal (fun i => (w i : ℂ))
        rw [diagonal_mul_diagonal]
        rfl }

def diagonalCircleType := ∀ n : ℕ, (Fin n → Circle) →* UValue n

def diagonalTorusValue (n : ℕ) : Subgroup (UValue n) := (diagonalCircleValue n).range

def diagonalTorusType := ∀ n : ℕ, Subgroup (UValue n)

def diagonalEquivType : Prop :=
  ∀ n : ℕ, ∃ e : (Fin n → Circle) ≃* diagonalTorusValue n,
    Continuous e ∧ Continuous e.symm ∧
    ∀ z, (e z : UValue n) = diagonalCircleValue n z

/-- The smooth structure on the product of circles agrees with smoothness
in the ambient real manifold of complex matrices along the diagonal inclusion. -/
def diagonalSmoothType : Prop :=
  ∀ (n : ℕ) {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (f : M → Fin n → Circle),
    ContMDiff 𝓘(ℝ, E) (ModelWithCorners.pi (fun _ : Fin n => 𝓡 1)) ∞ f ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin n → Fin n → ℂ) ∞
        (fun x i j => subgroupMatrixValValue (UValue n) (diagonalCircleValue n (f x)) i j)

def unitaryCompactType : Prop := ∀ n : ℕ, CompactSpace (UValue n)

def unitaryDiagonalizeType : Prop :=
  ∀ (n : ℕ) (A : UValue n), ∃ (P : UValue n) (z : Fin n → Circle),
    A = P * diagonalCircleValue n z * P⁻¹

def unitaryPathConnectedType : Prop := ∀ n : ℕ, PathConnectedSpace (UValue n)

def matrixCentralizerType : Prop :=
  ∀ (n : ℕ) (A : CMatrix n),
    (∀ t : diagonalTorusValue n, Commute A (subgroupMatrixValValue (UValue n) t.val)) ↔
      ∀ i j, i ≠ j → A i j = 0

def diagonalCentralizerType : Prop :=
  ∀ n : ℕ, Subgroup.centralizer (diagonalTorusValue n : Set (UValue n)) = diagonalTorusValue n

def diagonalMaximalType : Prop := ∀ n : ℕ, IsMaximalTorusValue (diagonalTorusValue n)

end

end Specs.GeoEleven.UnitaryDiagonal
