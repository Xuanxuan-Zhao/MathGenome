import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.ScottSober
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.D01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D01_05

namespace JointFoundations.FND07

universe u
variable {P : Type u} [PartialOrder P]

theorem scottLocalCompactSober (hP : IsContinuousDcpo P) :
    letI := Topology.scott P Set.univ
    (∀ U : Set P, IsOpen U → ∀ x ∈ U, ∃ V K : Set P,
      IsOpen V ∧ IsCompact K ∧ x ∈ V ∧ V ⊆ K ∧ K ⊆ U) ∧ IsSober P := by
  let := Topology.scott P Set.univ
  refine ⟨?_, scottSober hP⟩
  intro U hU x hx
  obtain ⟨upper, inacc⟩ := (scottOpen_iff U).mp hU
  obtain ⟨hd, hj⟩ := hP.2 x
  obtain ⟨a, ha, hau⟩ := inacc _ hd x hj hx
  refine ⟨wayAboveSet a, principalUpper a, isOpen_wayAboveSet hP a, ?_, ha,
    fun y hy => d01_wayBelow_le hP.1 (a := a) (x := y) hy, fun _ hy => upper hy hau⟩
  apply isCompact_of_finite_subcover
  intro ι W hW cover
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cover (show a ∈ principalUpper a from le_rfl))
  refine ⟨{i}, ?_⟩
  intro y hy
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i,
    ((scottOpen_iff _).mp (hW i)).1 hy hi⟩

theorem lawsonHausdorff (hP : IsContinuousDcpo P) : @T2Space P (Topology.lawson P) := by
  let := Topology.lawson P
  have sep (x y : P) (h : ¬ x ≤ y) :
      ∃ U V : Set P, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
    have ex : ∃ a ∈ wayBelowSet x, ¬ a ≤ y := by
      by_contra hn
      exact h ((hP.2 x).2.2 (show y ∈ upperBounds (wayBelowSet x) from
        fun a ha => Classical.byContradiction fun hay => hn ⟨a, ha, hay⟩))
    obtain ⟨a, ha, hay⟩ := ex
    refine ⟨wayAboveSet a, (principalUpper a)ᶜ,
      (isOpen_wayAboveSet hP a).mono Topology.lawson_le_scott,
      (lawsonClosed_principalUpper a).isOpen_compl, ha, hay, ?_⟩
    exact Set.disjoint_left.mpr fun z hz hn =>
      hn (d01_wayBelow_le hP.1 (a := a) (x := z) hz)
  constructor
  intro x y hne
  by_cases h : x ≤ y
  · obtain ⟨V, U, hv, hu, hy, hx, hd⟩ := sep y x (fun hyx => hne (le_antisymm h hyx))
    exact ⟨U, V, hu, hv, hx, hy, hd.symm⟩
  · exact sep x y h

theorem lawsonCompactHausdorff (bpi : BPI.{u}) (L : Type u) [CompleteLattice L]
    (hL : IsContinuousDcpo L) :
    @CompactSpace L (Topology.lawson L) ∧ @T2Space L (Topology.lawson L) :=
  ⟨lawsonCompact bpi L, lawsonHausdorff hL⟩

end JointFoundations.FND07
