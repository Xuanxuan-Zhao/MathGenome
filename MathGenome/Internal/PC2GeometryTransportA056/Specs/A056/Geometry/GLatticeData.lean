import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.GroupTheory.Index

noncomputable section
open scoped ENNReal
namespace A056.GLattice

/- An invertible real matrix acts as a linear equivalence in standard Euclidean
coordinates. Allow dimension zero for intrinsic calculations in a span. -/

def columns : ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → Module.Basis (Fin n) ℝ (E n) :=
  fun {n} B => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map B

def lattice : ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → Submodule ℤ (E n) :=
  fun {_} B => Submodule.span ℤ (Set.range (columns B))

def isFull : ∀ {n : ℕ}, Submodule ℤ (E n) → Prop :=
  fun {_} L => ∃ B, L = lattice B

def integerGrid : ∀ {n : ℕ}, Set (E n) :=
  fun {_}  => {x | ∀ i, x i ∈ Set.range (algebraMap ℤ ℝ)}

def cell : ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → Set (E n) :=
  fun {_} B => B '' {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}

def covolume : ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → ℝ≥0∞ :=
  fun {n} B => euclideanVolume n (cell B)

/-- For S ≤ L this is [L : S]. -/
def index : ∀ {n : ℕ}, Submodule ℤ (E n) → Submodule ℤ (E n) → ℕ :=
  fun {_} L S => S.toAddSubgroup.relIndex L.toAddSubgroup

def dual : ∀ {n : ℕ}, Submodule ℤ (E n) → Submodule ℤ (E n) :=
  fun {_} L => {
    carrier := {u | ∀ v ∈ L, inner ℝ u v ∈ Set.range (algebraMap ℤ ℝ)}
    zero_mem' := fun v _ => ⟨0, by simp⟩
    add_mem' := by
      intro x y hx hy v hv
      obtain ⟨a, ha⟩ := hx v hv
      obtain ⟨b, hb⟩ := hy v hv
      exact ⟨a + b, by rw [map_add, ha, hb, inner_add_left]⟩
    smul_mem' := by
      intro z x hx v hv
      obtain ⟨a, ha⟩ := hx v hv
      exact ⟨z * a, by rw [map_mul, ha, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left]
                       rfl⟩ }

def embed : ∀ {r n : ℕ}, (E r →ₗᵢ[ℝ] E n) → Submodule ℤ (E r) → Submodule ℤ (E n) :=
  fun {_ _} e L => L.map (e.toLinearMap.restrictScalars ℤ)

def spanCell : ∀ {r n : ℕ}, (E r →ₗᵢ[ℝ] E n) → (E r ≃ₗ[ℝ] E r) → Set (E n) :=
  fun {_ _} e B => e '' cell B

def spanVolume : ∀ {r n : ℕ}, (E r →ₗᵢ[ℝ] E n) → Set (E n) → ℝ≥0∞ :=
  fun {r _} e S => euclideanVolume r (e ⁻¹' S)

/-- Transport the intrinsic dual, keeping it inside the span. -/
def spanDual : ∀ {r n : ℕ}, (E r →ₗᵢ[ℝ] E n) → Submodule ℤ (E r) → Submodule ℤ (E n) :=
  fun {_ _} e L => embed e (dual L)

namespace Spec

def columnsType := ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → Module.Basis (Fin n) ℝ (E n)
def columnsValue : columnsType :=
  fun {n} B => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map B

def latticeType := ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → Submodule ℤ (E n)
def latticeValue : latticeType :=
  fun {_} B => Submodule.span ℤ (Set.range (columns B))

def isFullType := ∀ {n : ℕ}, Submodule ℤ (E n) → Prop
def isFullValue : isFullType :=
  fun {_} L => ∃ B, L = lattice B

def integerGridType := ∀ {n : ℕ}, Set (E n)
def integerGridValue : integerGridType :=
  fun {_}  => {x | ∀ i, x i ∈ Set.range (algebraMap ℤ ℝ)}

def cellType := ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → Set (E n)
def cellValue : cellType :=
  fun {_} B => B '' {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}

def covolumeType := ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → ℝ≥0∞
def covolumeValue : covolumeType :=
  fun {n} B => euclideanVolume n (cell B)

def indexType := ∀ {n : ℕ}, Submodule ℤ (E n) → Submodule ℤ (E n) → ℕ
def indexValue : indexType :=
  fun {_} L S => S.toAddSubgroup.relIndex L.toAddSubgroup

def dualType := ∀ {n : ℕ}, Submodule ℤ (E n) → Submodule ℤ (E n)
def dualValue : dualType :=
  fun {_} L => {
    carrier := {u | ∀ v ∈ L, inner ℝ u v ∈ Set.range (algebraMap ℤ ℝ)}
    zero_mem' := fun v _ => ⟨0, by simp⟩
    add_mem' := by
      intro x y hx hy v hv
      obtain ⟨a, ha⟩ := hx v hv
      obtain ⟨b, hb⟩ := hy v hv
      exact ⟨a + b, by rw [map_add, ha, hb, inner_add_left]⟩
    smul_mem' := by
      intro z x hx v hv
      obtain ⟨a, ha⟩ := hx v hv
      exact ⟨z * a, by rw [map_mul, ha, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left]
                       rfl⟩ }

def embedType := ∀ {r n : ℕ}, (E r →ₗᵢ[ℝ] E n) → Submodule ℤ (E r) → Submodule ℤ (E n)
def embedValue : embedType :=
  fun {_ _} e L => L.map (e.toLinearMap.restrictScalars ℤ)

def spanCellType := ∀ {r n : ℕ}, (E r →ₗᵢ[ℝ] E n) → (E r ≃ₗ[ℝ] E r) → Set (E n)
def spanCellValue : spanCellType :=
  fun {_ _} e B => e '' cell B

def spanVolumeType := ∀ {r n : ℕ}, (E r →ₗᵢ[ℝ] E n) → Set (E n) → ℝ≥0∞
def spanVolumeValue : spanVolumeType :=
  fun {r _} e S => euclideanVolume r (e ⁻¹' S)

def spanDualType := ∀ {r n : ℕ}, (E r →ₗᵢ[ℝ] E n) → Submodule ℤ (E r) → Submodule ℤ (E n)
def spanDualValue : spanDualType :=
  fun {_ _} e L => embed e (dual L)

def lattice_eq_image : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n),
    (lattice B : Set (E n)) = B '' integerGrid

def embed_span : Prop :=
  ∀ {r n : ℕ} (e : E r →ₗᵢ[ℝ] E n) (B : E r ≃ₗ[ℝ] E r),
    Submodule.span ℝ (embed e (lattice B) : Set (E n)) = LinearMap.range e.toLinearMap

def spanVolume_cell : Prop :=
  ∀ {r n : ℕ} (e : E r →ₗᵢ[ℝ] E n) (B : E r ≃ₗ[ℝ] E r),
    spanVolume e (spanCell e B) = covolume B

def covolume_zero : Prop :=
  ∀ (B : E 0 ≃ₗ[ℝ] E 0), covolume B = 1

end Spec
end A056.GLattice
