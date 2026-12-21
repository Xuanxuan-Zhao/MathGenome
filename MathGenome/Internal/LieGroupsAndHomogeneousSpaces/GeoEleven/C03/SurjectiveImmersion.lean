import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.RankForms
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SurjectiveImmersion
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactness.Lindelof

open Set
open scoped ContDiff Manifold

namespace GeoEleven

section

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
  {f : M → N}

private theorem exists_compact_immersion_neighborhood
    (hf : SmoothImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) f)
    (hdim : Module.finrank ℝ E < Module.finrank ℝ F) (x : M) :
    ∃ K : Set M, IsCompact K ∧ x ∈ interior K ∧ interior (f '' K) = ∅ := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨_, a, b, hxa, _, _, _, hmaps, hform⟩ := immersionNormalForm hf.1 (hf.2 x)
  obtain ⟨K, hK, hxK, hKa⟩ := exists_compact_subset a.open_source hxa
  refine ⟨K, hK, hxK, Set.not_nonempty_iff_eq_empty.mp ?_⟩
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ E))
  let : Nontrivial W := Module.finrank_pos_iff.mp (by
    rw [show Module.finrank ℝ W = Module.finrank ℝ F - Module.finrank ℝ E from
      finrank_euclideanSpace_fin]
    exact Nat.sub_pos_of_lt hdim)
  intro hnonempty
  have hb : interior (f '' K) ⊆ b.source :=
    interior_subset.trans (by
      rintro _ ⟨y, hy, rfl⟩
      exact hmaps (hKa hy))
  have hopen : IsOpen (Prod.snd '' (b '' interior (f '' K)) : Set W) :=
    isOpenMap_snd _ (b.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_interior hb)
  have hsubset : (Prod.snd '' (b '' interior (f '' K)) : Set W) ⊆ {0} := by
    rintro _ ⟨_, ⟨_, hy, rfl⟩, rfl⟩
    obtain ⟨y, hyK, rfl⟩ := interior_subset hy
    rw [hform y (hKa hyK)]
    rfl
  have hempty := interior_maximal hsubset hopen
  rw [interior_singleton] at hempty
  exact (hnonempty.image b |>.image Prod.snd).ne_empty (subset_empty_iff.mp hempty)

private theorem finrank_eq_of_surjective_immersion [Nonempty N]
    (hf : SmoothImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) f) (hs : Function.Surjective f) :
    Module.finrank ℝ E = Module.finrank ℝ F := by
  let : Nonempty M := hs.nonempty
  have hle : Module.finrank ℝ E ≤ Module.finrank ℝ F := by
    obtain ⟨x⟩ := ‹Nonempty M›
    exact (immersionNormalForm hf.1 (hf.2 x)).1.trans (min_le_right _ _)
  refine hle.antisymm (le_of_not_gt fun hlt ↦ ?_)
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace F N
  choose K hK hxK hKimage using fun x ↦ exists_compact_immersion_neighborhood hf hlt x
  have hcover : (univ : Set M) ⊆ ⋃ x, interior (K x) :=
    fun x _ ↦ mem_iUnion.mpr ⟨x, hxK x⟩
  obtain ⟨index, hindex⟩ :=
    isLindelof_univ.indexed_countable_subcover (fun x ↦ interior (K x))
      (fun _ ↦ isOpen_interior) hcover
  have himageCover : (⋃ n, f '' K (index n)) = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hindex (mem_univ x))
    exact mem_iUnion.mpr ⟨n, mem_image_of_mem f (interior_subset hn)⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n ↦ ((hK (index n)).image hf.1.continuous).isClosed) himageCover
  exact hn.ne_empty (hKimage (index n))

end

open Specs.GeoEleven.SurjectiveImmersion

theorem surjectiveImmersion : @surjectiveImmersionType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f hf hs
  have hdim := finrank_eq_of_surjective_immersion hf hs
  refine ⟨hdim, fun x ↦ ?_⟩
  have hT : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, F) (f x)) := by
    rw [(tangentSpaceCastModel 𝓘(ℝ, E) x).toLinearEquiv.finrank_eq,
      (tangentSpaceCastModel 𝓘(ℝ, F) (f x)).toLinearEquiv.finrank_eq]
    exact hdim
  let : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    (tangentSpaceCastModel 𝓘(ℝ, E) x).symm.toLinearEquiv.finiteDimensional
  let : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, F) (f x)) :=
    (tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm.toLinearEquiv.finiteDimensional
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hT
    (f := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x).toLinearMap)).mp (hf.2 x)
  exact (localInverse hf.1 ⟨hf.2 x, hsurj⟩).choose

theorem bijectiveImmersion : @bijectiveImmersionType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f hf hb
  have hlocal : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := by
    intro x
    let : Nonempty N := ⟨f x⟩
    exact (surjectiveImmersion hf hb.surjective).2 x
  exact ⟨hlocal.diffeomorphOfBijective hb, fun _ ↦ rfl⟩

end GeoEleven
