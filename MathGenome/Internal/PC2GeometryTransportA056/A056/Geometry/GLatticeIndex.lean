import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeIndex
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLatticeCell

open MeasureTheory
open scoped ENNReal
namespace A056.GLattice

theorem cell_transversal {r : ℕ} (B C : E r ≃ₗ[ℝ] E r) : lattice C ≤ lattice B →
    (cell C ∩ (lattice B : Set (E r))).Finite ∧
    ∀ x ∈ lattice B, ∃! y : E r, y ∈ cell C ∩ (lattice B : Set (E r)) ∧ x - y ∈ lattice C := by
  intro h
  refine ⟨lattice_finite_inter B ?_, ?_⟩
  · rw [cell_eq_fundamentalDomain]
    exact ZSpan.fundamentalDomain_isBounded _
  intro x hx
  obtain ⟨v, hv, hu⟩ := cell_partition C x
  refine ⟨x - (v : E r), ⟨⟨hv, (lattice B).sub_mem hx (h v.property)⟩, ?_⟩, ?_⟩
  · rw [sub_sub_cancel]
    exact v.property
  rintro y ⟨⟨hy, _⟩, hxy⟩
  have he := hu (⟨x - y, hxy⟩ : lattice C) (by simpa using hy)
  rw [← he]
  exact (sub_sub_cancel x y).symm

theorem covolume_index {r : ℕ} (B C : E r ≃ₗ[ℝ] E r) : lattice C ≤ lattice B →
    0 < index (lattice B) (lattice C) ∧
    covolume C = (index (lattice B) (lattice C) : ℝ≥0∞) * covolume B := by
  intro h
  have hB := ZLattice.covolume_pos (lattice B) volume
  have hC := ZLattice.covolume_pos (lattice C) volume
  have hr := ZLattice.covolume_div_covolume_eq_relIndex' _ _ h
  change _ = (index (lattice B) (lattice C) : ℝ) at hr
  constructor
  · have hp := (div_pos hC hB).trans_eq hr
    exact_mod_cast hp
  rw [covolume_eq_zlattice, covolume_eq_zlattice B, euclideanVolume,
      (div_eq_iff hB.ne').mp hr, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]

private theorem mem_embed_iff {r n : ℕ} (e : E r →ₗᵢ[ℝ] E n)
    (L : Submodule ℤ (E r)) (x : E r) : e x ∈ embed e L ↔ x ∈ L :=
  e.injective.mem_set_image

private theorem le_of_embed_le {r n : ℕ} {e : E r →ₗᵢ[ℝ] E n}
    {L S : Submodule ℤ (E r)} (h : embed e S ≤ embed e L) : S ≤ L :=
  fun x hx => (mem_embed_iff e L x).mp (h ((mem_embed_iff e S x).mpr hx))

theorem spanCell_transversal {r n : ℕ} (e : E r →ₗᵢ[ℝ] E n) (B C : E r ≃ₗ[ℝ] E r) :
    embed e (lattice C) ≤ embed e (lattice B) →
    (spanCell e C ∩ (embed e (lattice B) : Set (E n))).Finite ∧
    ∀ x ∈ embed e (lattice B), ∃! y : E n,
      y ∈ spanCell e C ∩ (embed e (lattice B) : Set (E n)) ∧ x - y ∈ embed e (lattice C) := by
  intro h
  obtain ⟨hf, ht⟩ := cell_transversal B C (le_of_embed_le h)
  have hi : spanCell e C ∩ (embed e (lattice B) : Set (E n)) =
      e '' (cell C ∩ (lattice B : Set (E r))) :=
    (Set.image_inter e.injective).symm
  rw [hi]
  refine ⟨hf.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change ∃! y : E n, y ∈ _ ∧ e x - y ∈ embed e (lattice C)
  obtain ⟨y, ⟨hy, hxy⟩, hu⟩ := ht x hx
  refine ⟨e y, ⟨⟨y, hy, rfl⟩, ?_⟩, ?_⟩
  · rw [← map_sub, mem_embed_iff]
    exact hxy
  rintro _ ⟨⟨z, hz, rfl⟩, hxz⟩
  rw [← map_sub, mem_embed_iff] at hxz
  exact congrArg e (hu z ⟨hz, hxz⟩)

theorem spanVolume_index {r n : ℕ} (e : E r →ₗᵢ[ℝ] E n) (B C : E r ≃ₗ[ℝ] E r) :
    embed e (lattice C) ≤ embed e (lattice B) →
    0 < index (embed e (lattice B)) (embed e (lattice C)) ∧
    spanVolume e (spanCell e C) =
      (index (embed e (lattice B)) (embed e (lattice C)) : ℝ≥0∞) * spanVolume e (spanCell e B) := by
  intro h
  have hi : index (embed e (lattice B)) (embed e (lattice C)) =
      index (lattice B) (lattice C) :=
    AddSubgroup.relIndex_map_map_of_injective (f := e.toLinearMap.toAddMonoidHom)
      (lattice C).toAddSubgroup (lattice B).toAddSubgroup e.injective
  rw [hi, spanVolume_cell, spanVolume_cell]
  exact covolume_index B C (le_of_embed_le h)

end A056.GLattice
