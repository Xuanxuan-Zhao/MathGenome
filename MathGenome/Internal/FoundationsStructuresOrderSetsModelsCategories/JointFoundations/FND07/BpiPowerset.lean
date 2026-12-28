import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.BpiPowerset
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Bases.Finite

universe u
namespace JointFoundations.FND07
open Filter

abbrev BPI : Prop := Specs.JointFoundations.FND07.BPI.{u}

variable {X : Type u}

-- Predicates modulo eventual equality form the quotient of the powerset.
@[instance_reducible] private def predicateAlgebra (F : Filter X) : BooleanAlgebra (Germ F Prop) where
  compl := Germ.map Not
  inf_compl_le_bot a := Germ.inductionOn a fun f =>
    Eventually.of_forall fun x h => h.2 h.1
  top_le_sup_compl a := Germ.inductionOn a fun f =>
    Eventually.of_forall fun x _ => Classical.em (f x)
  le_top := fun _ => le_top
  bot_le := fun _ => bot_le

def projectSet (F : Filter X) (s : Set X) : Germ F Prop :=
  Germ.ofFun (fun x => x ∈ s)

-- Membership of the symmetric difference in the dual ideal means its
-- complement belongs to F. The germ operations thus descend modulo this ideal.
theorem germ_eq_iff_symmDiff (F : Filter X) (s t : Set X) :
    projectSet F s = projectSet F t ↔ ((s \ t) ∪ (t \ s))ᶜ ∈ F := by
  unfold projectSet
  rw [Germ.coe_eq]
  change {x | (x ∈ s) = (x ∈ t)} ∈ F ↔ _
  have e : {x | (x ∈ s) = (x ∈ t)} = ((s \ t) ∪ (t \ s))ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, eq_iff_iff, Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
    tauto
  rw [e]

theorem extendFilter (bpi : BPI.{u}) {X : Type u} (F : Filter X) (hF : F.NeBot) :
    ∃ U : Ultrafilter X, (U : Filter X) ≤ F := by
  let _ := predicateAlgebra F
  obtain ⟨I, hI⟩ := bpi (Germ F Prop)
  let G : Filter X := {
    sets := {s | projectSet F s ∉ I}
    univ_sets := hI.toIsProper.top_notMem
    sets_of_superset := by
      intro s t hs hst ht
      have le : projectSet F s ≤ projectSet F t :=
        Eventually.of_forall fun _ hx => hst hx
      exact hs (I.lower le ht)
    inter_sets := by
      intro s t hs ht h
      exact (hI.mem_or_mem (x := projectSet F s) (y := projectSet F t) h).elim hs ht
  }
  have dichotomy : ∀ s : Set X, sᶜ ∉ G ↔ s ∈ G := by
    intro s
    change ¬ (projectSet F s)ᶜ ∉ I ↔ projectSet F s ∉ I
    rw [not_not]
    exact ⟨hI.toIsProper.notMem_of_compl_mem, hI.compl_mem_of_notMem⟩
  refine ⟨Ultrafilter.ofComplNotMemIff G dichotomy, ?_⟩
  intro s hs
  have e : projectSet F s = ⊤ := by
    change projectSet F s = projectSet F Set.univ
    rw [germ_eq_iff_symmDiff]
    simpa [Set.sdiff_eq] using hs
  change projectSet F s ∉ I
  rw [e]
  exact hI.toIsProper.top_notMem

theorem extendFIP (bpi : BPI.{u}) {X : Type u} (S : Set (Set X))
    (h : ∀ T ⊆ S, T.Finite → (⋂₀ T).Nonempty) :
    ∃ U : Ultrafilter X, S ⊆ U.sets := by
  obtain ⟨U, hU⟩ := extendFilter bpi (generate S) (generate_neBot_iff.mpr h)
  exact ⟨U, fun _ hs => hU (GenerateSets.basic hs)⟩

end JointFoundations.FND07
