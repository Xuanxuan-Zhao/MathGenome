import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyRows
import Mathlib.Analysis.InnerProductSpace.Dual

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem affine_row [FiniteDimensional ℝ V] (f : V →ᵃ[ℝ] ℝ) (x : V) :
    ⟪(toDual ℝ V).symm f.linear.toContinuousLinearMap, x⟫ ≤ -f 0 ↔ f x ≤ 0 := by
  rw [toDual_symm_apply]
  have h := f.linear_apply_vsub x 0
  simp only [vsub_eq_sub, sub_zero] at h
  change f.linear x ≤ -f 0 ↔ _
  rw [h, sub_le_iff_le_add, neg_add_cancel]

theorem isPolyhedron_iff_affine [FiniteDimensional ℝ V] (P : Set V) :
    IsPolyhedron P ↔ VariationalNotes.ConvexGeometry.IsPolyhedron P := by
  classical
  constructor
  · rintro ⟨ι, hι, a, b, rfl⟩
    letI := Fintype.ofFinite ι
    let f : ι → V →ᵃ[ℝ] ℝ := fun i =>
      (innerSL ℝ (a i)).toLinearMap.toAffineMap - AffineMap.const ℝ V (b i)
    refine ⟨Finset.univ.image f, ?_⟩
    ext x
    simp only [rowPolyhedron, Set.mem_setOf_eq, Finset.forall_mem_image,
      Finset.mem_univ, forall_true_left]
    exact forall_congr' fun i => (sub_nonpos : ⟪a i, x⟫ - b i ≤ 0 ↔ _).symm
  · rintro ⟨s, rfl⟩
    -- Reindex the finite family into Type, even when V lives in a larger universe.
    let e := (Fintype.equivFin ↥s).symm
    let f := fun i => (e i).val
    refine ⟨Fin (Fintype.card ↥s), inferInstance,
      fun i => (toDual ℝ V).symm (f i).linear.toContinuousLinearMap,
      fun i => -f i 0, ?_⟩
    ext x
    constructor
    · intro hx i
      exact (affine_row (f i) x).mpr (hx _ (e i).property)
    · intro hx g hg
      obtain ⟨i, hi⟩ := e.surjective ⟨g, hg⟩
      have h := (affine_row (f i) x).mp (hx i)
      simpa only [f, hi] using h

private theorem rowPolyhedron_eq_iInter {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ) :
    rowPolyhedron a b = ⋂ i, {x | ⟪a i, x⟫ ≤ b i} := by
  ext x
  simp [rowPolyhedron]

theorem IsPolyhedron.isClosed {P : Set V} (h : IsPolyhedron P) : IsClosed P := by
  obtain ⟨ι, _, a, b, rfl⟩ := h
  rw [rowPolyhedron_eq_iInter]
  exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const

theorem IsPolyhedron.convex {P : Set V} (h : IsPolyhedron P) : Convex ℝ P := by
  obtain ⟨ι, _, a, b, rfl⟩ := h
  rw [rowPolyhedron_eq_iInter]
  exact convex_iInter fun i => convex_halfSpace_le (innerSL ℝ (a i)).toLinearMap.isLinear (b i)

theorem eventually_strict_inactive {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ}
    {x : V} (hx : x ∈ rowPolyhedron a b) :
    ∀ᶠ y in 𝓝 x, ∀ i, i ∉ activeIndices a b x → ⟪a i, y⟫ < b i := by
  apply eventually_all.mpr
  intro i
  by_cases hi : i ∈ activeIndices a b x
  · exact Eventually.of_forall fun _ hn => (hn hi).elim
  · have hlt : ⟪a i, x⟫ < b i := lt_of_le_of_ne (hx i) hi
    exact ((innerSL ℝ (a i)).continuous.continuousAt.eventually
      (gt_mem_nhds hlt)).mono fun _ hy _ => hy

end A056.Geometry
