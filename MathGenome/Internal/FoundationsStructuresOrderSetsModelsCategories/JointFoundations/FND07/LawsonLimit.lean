import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.ScottData
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.Finite

namespace JointFoundations.FND07

universe u

theorem lawsonLimit {L : Type u} [CompleteLattice L] (U : Ultrafilter L) :
    let S : Set L := {a | principalUpper a ∈ U}
    Dir S ∧ (∀ F : Set L, F.Finite → F ⊆ S → sSup F ∈ S) ∧
      U.toFilter ≤ @nhds L (Topology.lawson L) (sSup S) := by
  intro S
  have finiteJoin : ∀ F : Set L, F.Finite → F ⊆ S → sSup F ∈ S := by
    intro F hF hsub
    have hi : (⋂ a ∈ F, principalUpper a) ∈ U.toFilter :=
      (Filter.biInter_mem hF).2 fun _ ha => hsub ha
    exact Filter.mem_of_superset hi fun _ hx =>
      sSup_le fun a ha => Set.mem_iInter₂.mp hx a ha
  have hd : Dir S := by
    refine ⟨⟨_, finiteJoin ∅ Set.finite_empty (Set.empty_subset _)⟩, ?_⟩
    intro a ha b hb
    refine ⟨sSup {a,b}, finiteJoin _ (Set.finite_singleton b |>.insert a) ?_,
      le_sSup (by simp), le_sSup (by simp)⟩
    exact Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
  refine ⟨hd, finiteJoin, ?_⟩
  rw [lawson_eq_generateFrom, TopologicalSpace.nhds_generateFrom]
  refine le_iInf₂ ?_
  rintro V ⟨hs, hV⟩
  apply Filter.le_principal_iff.mpr
  rcases hV with hlow | hscott
  · obtain ⟨a, rfl⟩ := hlow
    exact Ultrafilter.compl_mem_iff_notMem.mpr fun ha =>
      hs (le_sSup (show a ∈ S from ha))
  · obtain ⟨upper, inacc⟩ := (scottOpen_iff V).mp hscott
    obtain ⟨a, ha, hav⟩ := inacc S hd _ (isLUB_sSup S) hs
    exact Filter.mem_of_superset (show principalUpper a ∈ U.toFilter from ha)
      fun _ h => upper h hav

end JointFoundations.FND07
