import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothCutoffs
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothPartitions
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! The closed-set and compact-set cutoff assertions of C01.06. -/
namespace Geo06.SmoothCutoffs

open Set Filter
open scoped Topology
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.PartitionData
open Specs.Geo06.SmoothCutoffs Specs.Geo06.SmoothPartitions

universe u

/-- The weight assigned to the open set is one off the closed support of the
weight assigned to the complement of the closed set. -/
private theorem cutoff_of_partition {M : Type u} [TopologicalSpace M]
    (smooth : (M → ℝ) → Prop) {A U : Set M}
    (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U)
    (partition : ∀ C : Bool → Set M, (∀ i, IsOpen (C i)) →
      (∀ x, ∃ i, x ∈ C i) → ∃ ρ : Bool → M → ℝ,
        (∀ i, smooth (ρ i)) ∧ (∀ i x, 0 ≤ ρ i x) ∧
          (∀ x, ∑ᶠ i, ρ i x = 1) ∧ IsSubordinate C ρ) :
    ∃ χ : M → ℝ, smooth χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∃ V : Set M, IsOpen V ∧ A ⊆ V ∧ EqOn χ (fun _ => 1) V) ∧
      sectionSupport χ ⊆ U := by
  let C : Bool → Set M := fun i => if i then U else Aᶜ
  have hOpen (i : Bool) : IsOpen (C i) := by
    cases i <;> simp [C, hU, hA.isOpen_compl]
  have hCover (x : M) : ∃ i, x ∈ C i := by
    by_cases hx : x ∈ A
    · exact ⟨true, hAU hx⟩
    · exact ⟨false, hx⟩
  obtain ⟨ρ, hsmooth, hnonneg, hsum, hsub⟩ := partition C hOpen hCover
  have hsum' (x : M) : ρ false x + ρ true x = 1 := by
    simpa [finsum_eq_sum_of_fintype, Fintype.sum_bool, add_comm] using hsum x
  refine ⟨ρ true, hsmooth true, ?_, ?_, hsub true⟩
  · intro x
    refine ⟨hnonneg true x, ?_⟩
    calc
      ρ true x ≤ ρ false x + ρ true x := le_add_of_nonneg_left (hnonneg false x)
      _ = 1 := hsum' x
  · refine ⟨(sectionSupport (ρ false))ᶜ, isClosed_closure.isOpen_compl, ?_, ?_⟩
    · intro x hx hxSupport
      exact hsub false hxSupport hx
    · intro x hx
      have hzero : ρ false x = 0 := Function.notMem_support.mp
        (fun h => hx (subset_closure h))
      simpa [hzero] using hsum' x

/-- Compact neighborhoods transfer from a model chart to its open source. -/
private theorem locallyCompactSpace_of_modelCharts {n : ℕ} {M : Type u} [TopologicalSpace M]
    (charts : ∀ x : M, ∃ (a : ModelKind) (e : ModelChart n a M), x ∈ e.source) :
    LocallyCompactSpace M := by
  refine ⟨fun x U hU => ?_⟩
  obtain ⟨a, e, hx⟩ := charts x
  let : LocallyCompactSpace (ModelSpace n a) :=
    (_root_.SmoothManifolds.isClosed_modelSet n a).locallyCompactSpace
  have hpre : e.symm ⁻¹' U ∈ 𝓝 (e x) := by
    rw [← e.symm_map_nhds_eq hx] at hU
    exact hU
  obtain ⟨K, hKx, hKsub, hK⟩ :=
    local_compact_nhds (Filter.inter_mem (e.open_target.mem_nhds (e.map_source hx)) hpre)
  refine ⟨e.symm '' K, ?_, image_subset_iff.mpr (hKsub.trans inter_subset_right),
    hK.image_of_continuousOn (e.continuousOn_symm.mono (hKsub.trans inter_subset_left))⟩
  rw [← e.symm_map_nhds_eq hx]
  exact image_mem_map hKx

theorem exists_smooth_cutoff : exists_smooth_cutoffType.{u} := by
  intro n a M _ S A U hA hU hAU
  exact cutoff_of_partition (ScalarSmooth S.smoothStructure.val) hA hU hAU
    (fun C hOpen hCover => by
      obtain ⟨ρ, ⟨hsmooth, hnonneg, _, hsum⟩, hsub⟩ :=
        Geo06.SmoothPartitions.exists_smooth_partition.{u, 0} S C hOpen hCover
      exact ⟨ρ, hsmooth, hnonneg, hsum, hsub⟩)

theorem exists_compactly_supported_smooth_cutoff :
    exists_compactly_supported_smooth_cutoffType.{u} := by
  intro n a M _ S A U hA hU hAU
  let := S.topologicalManifold.hausdorff
  let : LocallyCompactSpace M := locallyCompactSpace_of_modelCharts fun x => by
    obtain ⟨e, _, hx⟩ := S.topologicalManifold.covers x
    exact ⟨a, e, hx⟩
  obtain ⟨K, hK, hAK, hKU⟩ := exists_compact_between hA hU hAU
  obtain ⟨χ, hsmooth, h01, hOne, hsupp⟩ :=
    exists_smooth_cutoff S A (interior K) hA.isClosed isOpen_interior hAK
  exact ⟨χ, ⟨hsmooth, h01, hOne, hsupp.trans (interior_subset.trans hKU)⟩,
    hK.of_isClosed_subset isClosed_closure (hsupp.trans interior_subset)⟩

theorem exists_mixed_smooth_cutoff : exists_mixed_smooth_cutoffType.{u} := by
  intro n M _ S A U hA hU hAU
  exact cutoff_of_partition (MixedScalarSmoothValue S.smoothStructure.val) hA hU hAU
    (fun C hOpen hCover => by
      obtain ⟨ρ, hsmooth, hnonneg, _, hsum, hsub⟩ :=
        Geo06.SmoothPartitions.exists_mixed_smooth_partition.{u, 0} S C hOpen hCover
      exact ⟨ρ, hsmooth, hnonneg, hsum, hsub⟩)

theorem exists_mixed_compactly_supported_smooth_cutoff :
    exists_mixed_compactly_supported_smooth_cutoffType.{u} := by
  intro n M _ S A U hA hU hAU
  let := S.hausdorff
  let : LocallyCompactSpace M := locallyCompactSpace_of_modelCharts fun x => by
    obtain ⟨e, _, hx⟩ := S.smoothStructure.property.1.1 x
    exact ⟨e.1, e.2, hx⟩
  obtain ⟨K, hK, hAK, hKU⟩ := exists_compact_between hA hU hAU
  obtain ⟨χ, hsmooth, h01, hOne, hsupp⟩ :=
    exists_mixed_smooth_cutoff S A (interior K)
      hA.isClosed isOpen_interior hAK
  exact ⟨χ, ⟨hsmooth, h01, hOne, hsupp.trans (interior_subset.trans hKU)⟩,
    hK.of_isClosed_subset isClosed_closure (hsupp.trans interior_subset)⟩

end Geo06.SmoothCutoffs
