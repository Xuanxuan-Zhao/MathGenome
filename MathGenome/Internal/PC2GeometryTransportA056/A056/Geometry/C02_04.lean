import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C02_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyRows
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C01_01
import Batteries.Tactic.OpenPrivate

open Filter Topology
open scoped RealInnerProductSpace
open VariationalNotes.ConvexGeometry (mem_relativeInterior_iff_extendible)
open private mem_openSegment_extension from MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexGeometry.RelativeInteriorSegments
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ} {x : V}

abbrev C02_04.activeFace (a : ι → V) (b : ι → ℝ) (x : V) := A056.Geometry.activeFace a b x

private theorem activeFace_self (hx : x ∈ rowPolyhedron a b) : x ∈ activeFace a b x :=
  ⟨hx, fun _ hi => hi⟩

theorem activeFace_isFace (_hx : x ∈ rowPolyhedron a b) :
    IsFace (rowPolyhedron a b) (activeFace a b x) := by
  have hc : Convex ℝ (rowPolyhedron a b) :=
    IsPolyhedron.convex ⟨ι, inferInstance, a, b, rfl⟩
  constructor
  · intro y hy z hz r s hr hs hrs
    refine ⟨hc hy.1 hz.1 hr hs hrs, fun i hi => ?_⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hy.2 i hi, hz.2 i hi, ← add_mul, hrs, one_mul]
  · refine ⟨fun _ hy => hy.1, ?_⟩
    rintro y hy z hz _ hw ⟨r, s, hr, hs, hrs, rfl⟩
    refine ⟨hy, fun i hi => ?_⟩
    have he := hw.2 i hi
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at he
    apply (hy i).eq_or_lt.resolve_right
    intro hlt
    have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt hr)
      (mul_le_mul_of_nonneg_left (hz i) hs.le)
    rw [he, ← add_mul, hrs, one_mul] at h
    exact lt_irrefl _ h

private theorem active_step (hx : x ∈ rowPolyhedron a b) (v : V)
    (hv : ∀ i ∈ activeIndices a b x, ⟪a i, v⟫ = 0) :
    ∃ s : ℝ, 0 < s ∧ x + s • v ∈ activeFace a b x := by
  have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
  obtain ⟨s, hs, h⟩ := (ht.eventually (eventually_strict_inactive hx)).exists_gt
  have he : ∀ i ∈ activeIndices a b x, ⟪a i, x + s • v⟫ = b i := by
    intro i hi
    rw [inner_add_right, real_inner_smul_right, hv i hi, mul_zero, add_zero]
    exact hi
  refine ⟨s, hs, ?_, he⟩
  intro i
  by_cases hi : i ∈ activeIndices a b x
  · exact (he i hi).le
  · exact (h i hi).le

theorem activeFace_interior (hx : x ∈ rowPolyhedron a b) :
    x ∈ intrinsicInterior ℝ (activeFace a b x) := by
  apply (mem_relativeInterior_iff_extendible _ (activeFace_isFace hx).1 x
    (activeFace_self hx)).mpr
  intro y hy
  apply active_step hx
  intro i hi
  rw [inner_sub_right, hy.2 i hi, sub_eq_zero]
  exact hi

theorem activeFace_direction (hx : x ∈ rowPolyhedron a b) (v : V) :
    v ∈ affineDirection (activeFace a b x) ↔
      v ∈ affineDirection (rowPolyhedron a b) ∧ ∀ i ∈ activeIndices a b x, ⟪a i, v⟫ = 0 := by
  simp only [affineDirection, direction_affineSpan]
  constructor
  · intro hv
    refine ⟨vectorSpan_mono ℝ (fun _ hy => hy.1) hv, fun i hi => ?_⟩
    have h : vectorSpan ℝ (activeFace a b x) ≤
        LinearMap.ker (innerSL ℝ (a i)).toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]
      intro w hw
      obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_vsub.mp hw
      change ⟪a i, y - z⟫ = 0
      rw [inner_sub_right, hy.2 i hi, hz.2 i hi, sub_self]
    exact h hv
  · rintro ⟨_, h⟩
    obtain ⟨s, hs, hy⟩ := active_step hx v h
    apply (Submodule.smul_mem_iff _ hs.ne').mp
    simpa only [vsub_eq_sub, add_sub_cancel_left] using
      vsub_mem_vectorSpan ℝ hy (activeFace_self hx)

theorem IsFace.subset_of_intrinsicInterior_mem {P F G : Set V}
    (hF : IsFace P F) (hG : IsFace P G) (hx : x ∈ intrinsicInterior ℝ F)
    (hxG : x ∈ G) : F ⊆ G := by
  intro y hy
  obtain ⟨s, hs, hz⟩ := (mem_relativeInterior_iff_extendible F hF.1 x
    (intrinsicInterior_subset hx)).mp hx y hy
  exact hG.2.left_mem_of_mem_openSegment (hF.2.subset hy) (hF.2.subset hz) hxG
    (mem_openSegment_extension x y hs)

theorem activeFace_least (hx : x ∈ rowPolyhedron a b) :
    IsFace (rowPolyhedron a b) (activeFace a b x) ∧ x ∈ activeFace a b x ∧
    ∀ F, IsFace (rowPolyhedron a b) F → x ∈ F → activeFace a b x ⊆ F :=
  ⟨activeFace_isFace hx, activeFace_self hx, fun _ hF =>
    (activeFace_isFace hx).subset_of_intrinsicInterior_mem hF (activeFace_interior hx)⟩

theorem face_eq_activeFace {F : Set V} {x : V} (hF : IsFace (rowPolyhedron a b) F)
    (hx : x ∈ intrinsicInterior ℝ F) : F = activeFace a b x := by
  have hm := intrinsicInterior_subset hx
  obtain ⟨hf, hy, hl⟩ := activeFace_least (hF.2.subset hm)
  exact Set.Subset.antisymm (hF.subset_of_intrinsicInterior_mem hf hx hy) (hl F hF hm)

theorem activeFace_exposed (hx : x ∈ rowPolyhedron a b) :
    ∃ u, activeFace a b x = exposedFace (rowPolyhedron a b) u := by
  classical
  let S := (Set.toFinite (activeIndices a b x)).toFinset
  have hS (i : ι) : i ∈ S ↔ i ∈ activeIndices a b x := Set.Finite.mem_toFinset _
  refine ⟨∑ i ∈ S, a i, ?_⟩
  ext y
  constructor
  · intro hy
    refine ⟨hy.1, fun z hz => ?_⟩
    rw [sum_inner, sum_inner]
    exact Finset.sum_le_sum fun i hi => (hz i).trans_eq (hy.2 i ((hS i).mp hi)).symm
  · intro hy
    refine ⟨hy.1, fun i hi => ?_⟩
    have hm := hy.2 x hx
    rw [sum_inner, sum_inner] at hm
    apply (hy.1 i).eq_or_lt.resolve_right
    intro hlt
    apply (not_lt_of_ge hm)
    apply Finset.sum_lt_sum
    · intro j hj
      exact (hy.1 j).trans_eq (show ⟪a j, x⟫ = b j from (hS j).mp hj).symm
    · exact ⟨i, (hS i).mpr hi, hlt.trans_eq (show ⟪a i, x⟫ = b i from hi).symm⟩

theorem face_exposed {P F : Set V} (hP : IsPolyhedron P) (hF : IsFace P F)
    (hne : F.Nonempty) : ∃ u, F = exposedFace P u := by
  obtain ⟨ι, _, a, b, rfl⟩ := hP
  obtain ⟨x, hx⟩ := relativeInterior_nonempty F hF.1 hne
  rw [face_eq_activeFace hF hx]
  exact activeFace_exposed (hF.2.subset (intrinsicInterior_subset hx))

end A056.Geometry
