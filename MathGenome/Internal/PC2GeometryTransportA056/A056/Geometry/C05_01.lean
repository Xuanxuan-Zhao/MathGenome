import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C05_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLatticeIndex

open scoped ENNReal
namespace A056.GLattice
variable {r n : ℕ}

theorem dual_lattice (B : E r ≃ₗ[ℝ] E r) :
    dual (lattice B) = lattice (invTranspose B) := by
  have coord (u : E r) (i : Fin r) :
      inner ℝ u (columns B i) = ((invTranspose B).symm u) i := by
    change inner ℝ u (B.toLinearMap (EuclideanSpace.basisFun (Fin r) ℝ i)) =
      (B.toLinearMap.adjoint u) i
    rw [← LinearMap.adjoint_inner_left, EuclideanSpace.inner_basisFun_real]
  ext u
  change u ∈ dual (lattice B) ↔ u ∈ (lattice (invTranspose B) : Set (E r))
  rw [lattice_eq_image]
  constructor
  · intro hu
    refine ⟨(invTranspose B).symm u, fun i => ?_, LinearEquiv.apply_symm_apply _ _⟩
    rw [← coord]
    exact hu _ (Submodule.subset_span (Set.mem_range_self i))
  rintro ⟨x, hx, rfl⟩ v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    rw [coord, LinearEquiv.symm_apply_apply]
    exact hx i
  | zero => exact ⟨0, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨a, ha⟩ := hv
    obtain ⟨b, hb⟩ := hw
    exact ⟨a + b, by rw [map_add, ha, hb, inner_add_right]⟩
  | smul z v _ hv =>
    obtain ⟨a, ha⟩ := hv
    refine ⟨z * a, ?_⟩
    rw [map_mul, ha, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
    rfl

theorem dual_dual_lattice (B : E r ≃ₗ[ℝ] E r) :
    dual (dual (lattice B)) = lattice B := by
  rw [dual_lattice, dual_lattice]
  congr 1
  apply LinearEquiv.toLinearMap_injective
  exact LinearMap.adjoint_adjoint B.toLinearMap

theorem covolume_invTranspose (B : E r ≃ₗ[ℝ] E r) :
    covolume (invTranspose B) = (covolume B)⁻¹ := by
  let b := EuclideanSpace.basisFun (Fin r) ℝ
  have hd : (invTranspose B).toLinearMap.det = B.symm.toLinearMap.det := by
    change B.symm.toLinearMap.adjoint.det = _
    rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint,
      Matrix.det_conjTranspose, LinearMap.det_toMatrix]
    simp
  rw [covolume_eq_det, covolume_eq_det, hd, LinearEquiv.det_coe_symm, abs_inv,
    ENNReal.ofReal_inv_of_pos (abs_pos.mpr B.isUnit_det'.ne_zero)]

theorem spanDual_eq (e : E r →ₗᵢ[ℝ] E n) (L : Submodule ℤ (E r)) :
    spanDual e L = dual (embed e L) ⊓ (LinearMap.range e.toLinearMap).restrictScalars ℤ := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, x, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    change inner ℝ (e x) (e y) ∈ _
    rw [e.inner_map_map]
    exact hx y hy
  · rintro ⟨hu, x, rfl⟩
    refine ⟨x, ?_, rfl⟩
    intro y hy
    rw [← e.inner_map_map x y]
    exact hu _ ⟨y, hy, rfl⟩

theorem spanCell_partition (e : E r →ₗᵢ[ℝ] E n) (B : E r ≃ₗ[ℝ] E r) :
    ∀ x ∈ LinearMap.range e.toLinearMap, ∃! v : embed e (lattice B),
      x - (v : E n) ∈ spanCell e B := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨v, hv, hu⟩ := cell_partition B x
  refine ⟨⟨e v, v, v.property, rfl⟩, ⟨_, hv, map_sub e x v⟩, ?_⟩
  rintro ⟨_, w, hw, rfl⟩ h
  change e x - e w ∈ e '' cell B at h
  rw [← map_sub, e.injective.mem_set_image] at h
  apply Subtype.ext
  exact congrArg (fun z : lattice B => e z) (hu ⟨w, hw⟩ h)

theorem translate_spanCell_volume (e : E r →ₗᵢ[ℝ] E n) (B : E r ≃ₗ[ℝ] E r) :
    ∀ v ∈ LinearMap.range e.toLinearMap,
      spanVolume e ((v + ·) '' spanCell e B) = spanVolume e (spanCell e B) := by
  rintro _ ⟨v, rfl⟩
  have he : (e v + ·) '' spanCell e B = e '' ((v + ·) '' cell B) := by
    rw [spanCell, Set.image_image, Set.image_image]
    simp only [map_add]
  change spanVolume e ((e v + ·) '' spanCell e B) = _
  rw [he, spanVolume_cell, spanVolume, Set.preimage_image_eq _ e.injective]
  exact translate_cell_volume B v

theorem full_lattice :
  ∀ {r : ℕ} (B : E r ≃ₗ[ℝ] E r),
    (∀ x : E r, ∃! v : lattice B, x - (v : E r) ∈ cell B) ∧
    (∀ v : E r, euclideanVolume r ((v + ·) '' cell B) = covolume B) ∧
    covolume B = ENNReal.ofReal |B.toLinearMap.det| ∧
    (∀ C, lattice B = lattice C → covolume B = covolume C) ∧
    (∀ C, lattice C ≤ lattice B →
      0 < index (lattice B) (lattice C) ∧
      covolume C = (index (lattice B) (lattice C) : ℝ≥0∞) * covolume B) ∧
    dual (lattice B) = lattice (invTranspose B) ∧
    covolume (invTranspose B) = (covolume B)⁻¹ ∧
    dual (dual (lattice B)) = lattice B := by
  intro r B
  exact ⟨cell_partition B, translate_cell_volume B, covolume_eq_det B,
    covolume_congr B, covolume_index B, dual_lattice B, covolume_invTranspose B,
    dual_dual_lattice B⟩

theorem intrinsic_lattice :
  ∀ {r n : ℕ} (e : E r →ₗᵢ[ℝ] E n) (B : E r ≃ₗ[ℝ] E r),
    (∀ x ∈ LinearMap.range e.toLinearMap, ∃! v : embed e (lattice B),
      x - (v : E n) ∈ spanCell e B) ∧
    (∀ v ∈ LinearMap.range e.toLinearMap,
      spanVolume e ((v + ·) '' spanCell e B) = spanVolume e (spanCell e B)) ∧
    spanVolume e (spanCell e B) = ENNReal.ofReal |B.toLinearMap.det| ∧
    (∀ C, embed e (lattice B) = embed e (lattice C) →
      spanVolume e (spanCell e B) = spanVolume e (spanCell e C)) ∧
    (∀ C, embed e (lattice C) ≤ embed e (lattice B) →
      0 < index (embed e (lattice B)) (embed e (lattice C)) ∧
      spanVolume e (spanCell e C) =
        (index (embed e (lattice B)) (embed e (lattice C)) : ℝ≥0∞) * spanVolume e (spanCell e B)) ∧
    (∀ L : Submodule ℤ (E r), spanDual e L =
      dual (embed e L) ⊓ (LinearMap.range e.toLinearMap).restrictScalars ℤ) ∧
    spanDual e (lattice B) = embed e (lattice (invTranspose B)) ∧
    spanVolume e (spanCell e (invTranspose B)) = (spanVolume e (spanCell e B))⁻¹ ∧
    dual (spanDual e (lattice B)) ⊓ (LinearMap.range e.toLinearMap).restrictScalars ℤ =
      embed e (lattice B) := by
  intro r n e B
  refine ⟨spanCell_partition e B, translate_spanCell_volume e B,
    (spanVolume_cell e B).trans (covolume_eq_det B), ?_, spanVolume_index e B,
    spanDual_eq e, ?_, ?_, ?_⟩
  · intro C h
    rw [spanVolume_cell, spanVolume_cell]
    apply covolume_congr
    ext x
    have hm (L : Submodule ℤ (E r)) : e x ∈ embed e L ↔ x ∈ L :=
      e.injective.mem_set_image
    rw [← hm, h, hm]
  · rw [spanDual, dual_lattice]
  · rw [spanVolume_cell, spanVolume_cell, covolume_invTranspose]
  · unfold spanDual
    rw [← spanDual_eq, spanDual, dual_dual_lattice]

end A056.GLattice
