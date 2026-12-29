import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C05_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLatticeCell
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

open MeasureTheory
namespace A056.GLattice

/-- Blichfeldt's principle for Lebesgue measurable sets of possibly infinite volume. -/
theorem blichfeldt {n : ℕ} [NeZero n] (B : E n ≃ₗ[ℝ] E n) {A : Set (E n)}
    (hA : NullMeasurableSet A (euclideanVolume n)) (hvol : covolume B < euclideanVolume n A) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x - y ∈ lattice B := by
  letI : Countable (lattice B).toAddSubgroup := lattice_countable B
  obtain ⟨u, v, huv, h⟩ :=
    exists_pair_mem_lattice_not_disjoint_vadd (cell_isAddFundamentalDomain B) hA hvol
  obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, he⟩ := Set.not_disjoint_iff.mp h
  change (v : E n) + y = (u : E n) + x at he
  refine ⟨x, hx, y, hy, ?_, ?_⟩
  · rintro rfl
    exact huv (Subtype.ext (add_right_cancel he.symm))
  · have hd : x - y = (v : E n) - (u : E n) := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm x]
      exact he.symm
    rw [hd]
    exact (lattice B).sub_mem v.property u.property

end A056.GLattice
