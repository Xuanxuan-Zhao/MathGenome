import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.RegularOpen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.PointTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D02_05

namespace JointFoundations.FND07
open Frames TopologicalSpace

/-- The complement of the largest element sent to false is an atom. -/
private theorem pointGivesAtom (p : Point RealRegularOpen) :
    ∃ a : RealRegularOpen, IsAtom a := by
  let z := sSup {b : RealRegularOpen | ¬ p b}
  have hz : ¬ p z := by
    intro h
    obtain ⟨b, hb, hp⟩ := (PointTopology.pointJoin p _).mp h
    exact hb hp
  have below (b : RealRegularOpen) (hb : ¬ p b) : b ≤ z :=
    le_sSup (s := {c : RealRegularOpen | ¬ p c}) hb
  obtain ⟨a, _, ha⟩ := realRegularBoolean.2 z
  refine ⟨a, ?_, ?_⟩
  · intro h
    have ht := ha.sup_eq_top
    rw [h, sup_bot_eq] at ht
    apply hz
    rw [ht]
    simp
  · intro b hb
    have hf : ¬ p b := by
      intro hp
      obtain ⟨c, _, hc⟩ := realRegularBoolean.2 b
      have hn : ¬ p c := by
        intro h
        have hm : p (b ⊓ c) := by rw [map_inf]; exact ⟨hp, h⟩
        rw [hc.inf_eq_bot] at hm
        simp at hm
      exact hb.not_ge (hc.le_left_iff.mpr (ha.symm.disjoint.mono_right (below c hn)))
    exact le_bot_iff.mp (le_trans (le_inf (below b hf) hb.le) ha.inf_eq_bot.le)

theorem realRegularOpenPointless :
    (∀ U : Opens ℝ, U ∈ Set.range realOpenNucleus ↔
      (U : Set ℝ) = interior (closure (U : Set ℝ))) ∧
    Nontrivial RealRegularOpen ∧ IsEmpty (Point RealRegularOpen) ∧
    ¬ Spatial RealRegularOpen := by
  have he : IsEmpty (Point RealRegularOpen) := by
    constructor
    intro p
    obtain ⟨a, ha⟩ := pointGivesAtom p
    exact realRegularAtomless a ha
  refine ⟨realRegularOpen_iff, ⟨⊥, ⊤, realRegularBounds.2.2⟩, he, ?_⟩
  intro h
  apply realRegularBounds.2.2
  apply h
  ext p
  exact (he.false p).elim

end JointFoundations.FND07
