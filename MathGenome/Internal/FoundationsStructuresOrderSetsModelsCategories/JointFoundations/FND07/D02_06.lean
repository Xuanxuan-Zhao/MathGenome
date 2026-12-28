import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D02_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.ScottFilterPoint
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.ScottData

open TopologicalSpace Specs.JointFoundations.FND07.HM
universe u
namespace JointFoundations.FND07

theorem scottFilterCriterion : Specs.JointFoundations.FND07.HM.criterion.{u} := by
  intro X _ F hu
  rw [scottOpen_iff]
  constructor
  · intro h D hn hd
    exact h.2 D ⟨hn, hd⟩ _ (isLUB_sSup D)
  · intro h
    refine ⟨hu, ?_⟩
    intro D hd x hx
    rw [hx.unique (isLUB_sSup D)]
    exact h D hd.1 hd.2

variable {X : Type u} [TopologicalSpace X]

private theorem compact_filter {K : Set X} (hc : IsCompact K) :
    scottFilter (neighborhoods K) := by
  have hu : IsUpperSet (neighborhoods K) := fun _ _ h hK => Set.Subset.trans hK h
  refine ⟨Set.subset_univ K, hu, fun _ h _ g _ hx => ⟨h hx, g hx⟩,
    (scottFilterCriterion _ hu).2 ?_⟩
  intro D hn hd h
  have cover : K ⊆ ⋃ U : D, (U.val : Set X) := by
    intro x hx
    obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.mp (h hx)
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun U : D => (U.val : Set X))
    (fun U => U.val.isOpen) cover
  obtain ⟨W, hw, hb⟩ := (dir_iff_finite_bounds (D := D)).mp ⟨hn, hd⟩
    (Subtype.val '' (t : Set D)) (by rintro _ ⟨U, _, rfl⟩; exact U.property)
    (t.finite_toSet.image _)
  refine ⟨W, hw, ?_⟩
  intro x hx
  obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact hb _ ⟨U, hU, rfl⟩ hxU

private theorem compact_intersection {F : Set (Opens X)} (hf : scottFilter F)
    (he : neighborhoods (intersection F) = F) : IsCompact (intersection F) := by
  classical
  apply isCompact_of_finite_subcover
  intro ι U ho hc
  let V : Finset ι → Opens X := fun t =>
    ⟨⋃ i ∈ t, U i, isOpen_biUnion fun i _ => ho i⟩
  have hm : Monotone V := fun _ _ h => Set.biUnion_subset_biUnion_left h
  have hd : DirectedOn (· ≤ ·) (Set.range V) := by
    rintro _ ⟨t, rfl⟩ _ ⟨s, rfl⟩
    exact ⟨V (t ⊔ s), ⟨_, rfl⟩, hm le_sup_left, hm le_sup_right⟩
  have hall : sSup (Set.range V) ∈ F := by
    rw [← he]
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc hx)
    refine Opens.mem_sSup.mpr ⟨V {i}, ⟨_, rfl⟩, ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self _, hi⟩
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (scottFilterCriterion F hf.2.1).mp hf.2.2.2
    (Set.range V) ⟨V ∅, ⟨_, rfl⟩⟩ hd hall
  exact ⟨t, fun _ hx => hx _ ht⟩

private theorem proper_iff (K : Set X) : K.Nonempty ↔ ⊥ ∉ neighborhoods K := by
  constructor
  · rintro ⟨x, hx⟩ h
    exact h hx
  · intro h
    by_contra hn
    exact h fun x hx => False.elim (hn ⟨x, hx⟩)

theorem hofmannMislove : Specs.JointFoundations.FND07.HM.hofmannMislove.{u} := by
  intro Y _ zorn hs
  have emptyN : neighborhoods (∅ : Set Y) = Set.univ :=
    Set.eq_univ_of_forall fun _ => Set.empty_subset _
  have fullI : intersection (Set.univ : Set (Opens Y)) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hx => hx ⊥ (Set.mem_univ _)
  refine ⟨fun K hc hk => ⟨compact_filter hc, hk, proper_iff K⟩, ?_,
    fun _ _ h _ g => Set.Subset.trans h g, fun _ _ h _ hx U hu => hx U (h hu),
    isCompact_empty, ?_, ?_, emptyN, fullI⟩
  · intro F hf
    obtain ⟨ht, hu, hi, ho⟩ := hf
    have he : neighborhoods (intersection F) = F := by
      ext V
      constructor
      · intro hv
        by_contra h
        have hp : ⊥ ∉ F := fun hb => h (hu bot_le hb)
        obtain ⟨x, hx, hall⟩ := scottFilterPoint zorn hs F ht hu hi hp
          ((scottFilterCriterion F hu).mp ho) V h
        exact hx (hv (a := x) hall)
      · exact fun hv _ hx => hx V hv
    refine ⟨compact_intersection ⟨ht, hu, hi, ho⟩ he, ?_, he, ?_⟩
    · unfold saturated
      rw [he]
    · exact (proper_iff _).trans (by rw [he])
  · unfold saturated
    rw [emptyN, fullI]
  · rw [← emptyN]
    exact compact_filter isCompact_empty

end JointFoundations.FND07
