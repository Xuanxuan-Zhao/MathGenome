import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.EuclideanData

noncomputable section
open scoped ENNReal
namespace A056
namespace GLatticeData

abbrev columns : ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → Module.Basis (Fin n) ℝ (E n) := @GLattice.columns
abbrev lattice : ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → Submodule ℤ (E n) := @GLattice.lattice
abbrev isFull : ∀ {n : ℕ}, Submodule ℤ (E n) → Prop := @GLattice.isFull
abbrev integerGrid : ∀ {n : ℕ}, Set (E n) := @GLattice.integerGrid
abbrev cell : ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → Set (E n) := @GLattice.cell
abbrev covolume : ∀ {n : ℕ}, (E n ≃ₗ[ℝ] E n) → ℝ≥0∞ := @GLattice.covolume
abbrev index : ∀ {n : ℕ}, Submodule ℤ (E n) → Submodule ℤ (E n) → ℕ := @GLattice.index
abbrev dual : ∀ {n : ℕ}, Submodule ℤ (E n) → Submodule ℤ (E n) := @GLattice.dual
abbrev embed : ∀ {r n : ℕ}, (E r →ₗᵢ[ℝ] E n) → Submodule ℤ (E r) → Submodule ℤ (E n) := @GLattice.embed
abbrev spanCell : ∀ {r n : ℕ}, (E r →ₗᵢ[ℝ] E n) → (E r ≃ₗ[ℝ] E r) → Set (E n) := @GLattice.spanCell
abbrev spanVolume : ∀ {r n : ℕ}, (E r →ₗᵢ[ℝ] E n) → Set (E n) → ℝ≥0∞ := @GLattice.spanVolume
abbrev spanDual : ∀ {r n : ℕ}, (E r →ₗᵢ[ℝ] E n) → Submodule ℤ (E r) → Submodule ℤ (E n) := @GLattice.spanDual

end GLatticeData
namespace GLattice

theorem lattice_eq_image {n : ℕ} (B : E n ≃ₗ[ℝ] E n) :
    (lattice B : Set (E n)) = B '' integerGrid := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have grid : (Submodule.span ℤ (Set.range b) : Set (E n)) = integerGrid := by
    ext x
    change x ∈ Submodule.span ℤ (Set.range b) ↔ ∀ i, x i ∈ Set.range (algebraMap ℤ ℝ)
    rw [b.mem_span_iff_repr_mem ℤ]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rw [← grid, lattice, columns, ← ZSpan.map]
  rfl

theorem embed_span {r n : ℕ} (e : E r →ₗᵢ[ℝ] E n) (B : E r ≃ₗ[ℝ] E r) :
    Submodule.span ℝ (embed e (lattice B) : Set (E n)) = LinearMap.range e.toLinearMap := by
  change Submodule.span ℝ (e.toLinearMap '' (lattice B : Set (E r))) = _
  rw [← Submodule.map_span, lattice, ZSpan.span_top, Submodule.map_top]

theorem spanVolume_cell {r n : ℕ} (e : E r →ₗᵢ[ℝ] E n) (B : E r ≃ₗ[ℝ] E r) :
    spanVolume e (spanCell e B) = covolume B := by
  rw [spanVolume, spanCell, Set.preimage_image_eq _ e.injective, covolume]

theorem covolume_zero (B : E 0 ≃ₗ[ℝ] E 0) : covolume B = 1 := by
  rw [covolume, euclideanVolume_zero, MeasureTheory.Measure.dirac_apply_of_mem]
  exact ⟨0, fun i => Fin.elim0 i, map_zero B⟩

end GLattice
end A056
