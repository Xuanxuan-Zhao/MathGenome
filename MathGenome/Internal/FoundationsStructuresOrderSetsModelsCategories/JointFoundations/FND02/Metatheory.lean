import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Metatheory
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Membership
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C02_01

open FirstOrder FirstOrder.Language
universe w

namespace JointFoundations.FND02

def Con (T : L.Theory) : Prop := Core.Con T

theorem soundness (T : L.Theory) (s : L.Sentence) (h : FND03.Proves T s)
    (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] : M ⊨ s :=
  FND03.provesSound h M

theorem completeness (T : L.Theory) (s : L.Sentence) :
    FND03.Proves T s ↔ Core.entails T s :=
  FND03.strongCompleteness T s

theorem con_iff_satisfiable (T : L.Theory) : Con T ↔ T.IsSatisfiable :=
  FND03.consistent_iff_isSatisfiable T

theorem con_iff_model (T : L.Theory) : Con T ↔ Nonempty (Theory.ModelType.{0,0,w} T) := by
  rw [con_iff_satisfiable]
  constructor
  · rintro ⟨M⟩
    exact ⟨M.ulift⟩
  · rintro ⟨M⟩
    exact Theory.Model.isSatisfiable M

theorem compactness (T : L.Theory) : T.IsSatisfiable ↔ T.IsFinitelySatisfiable :=
  Theory.isSatisfiable_iff_isFinitelySatisfiable

theorem con_of_finitelySatisfiable (T : L.Theory) (h : T.IsFinitelySatisfiable) : Con T :=
  (con_iff_satisfiable T).mpr ((compactness T).mpr h)

theorem con_of_finite_models (T : L.Theory)
    (h : ∀ S : Finset L.Sentence, (S : L.Theory) ⊆ T →
      Nonempty (Theory.ModelType.{0,0,w} (S : L.Theory))) : Con T := by
  apply con_of_finitelySatisfiable
  intro S hs
  exact (con_iff_satisfiable _).mp ((con_iff_model _).mpr (h S hs))

/-- Name the free variables by constants, then pull the finite set of
premises for the resulting sentence back to the original language. -/
theorem finite_consequence (T : L.Theory) {α : Type} (p : Form α) (h : Core.entails T p) :
    ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ T ∧ Core.entails S p := by
  classical
  have hp := Theory.models_formula_iff_onTheory_models_equivSentence.mp h
  obtain ⟨U, hu, hU⟩ := Theory.models_iff_finset_models.mp hp
  obtain ⟨S, hs, rfl⟩ := Finset.subset_set_image_iff.mp hu
  refine ⟨S, hs, Theory.models_formula_iff_onTheory_models_equivSentence.mpr ?_⟩
  rw [Finset.coe_image] at hU
  exact hU

private theorem entails_mono {T U : L.Theory} {α : Type} {p : Form α}
    (h : T ⊆ U) (hp : Core.entails T p) : Core.entails U p :=
  Theory.models_of_models_theory (fun _ hs => Theory.models_sentence_of_mem (h hs)) hp

theorem finite_consequences (T : L.Theory) {α : Type} (ps : List (Form α))
    (h : ∀ p ∈ ps, Core.entails T p) :
    ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ T ∧ ∀ p ∈ ps, Core.entails S p := by
  classical
  induction ps with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons p ps ih =>
    obtain ⟨S, hs, hp⟩ := finite_consequence T p (h p List.mem_cons_self)
    obtain ⟨U, hu, hps⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨S ∪ U, ?_⟩
    rw [Finset.coe_union]
    refine ⟨Set.union_subset hs hu, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact entails_mono Set.subset_union_left hp
    · exact entails_mono Set.subset_union_right (hps q hq)

end JointFoundations.FND02
