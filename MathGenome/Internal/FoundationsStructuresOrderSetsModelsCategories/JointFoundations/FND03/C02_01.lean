import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Sound
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Deduction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henkin
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TermModel
import Mathlib.ModelTheory.Satisfiability

open FirstOrder FirstOrder.Language
universe u v

namespace JointFoundations.FND03
variable {L : Language.{u,v}}

/-- Take the reduct of the closed-term model of a Henkin extension. -/
theorem consistent_iff_isSatisfiable (T : L.Theory) : Consistent T ↔ T.IsSatisfiable := by
  constructor
  · intro h
    obtain ⟨ι, ⟨i⟩, H, sub, hc, hw, dec, closed⟩ := henkinExtension h
    obtain ⟨_, ne, str, correct⟩ :=
      termModel.{_,_,0} H hc closed dec hw ⟨(L.con i).term⟩
    have truth := correct.2.2.2.2.2.1
    have : TermModel.Carrier H ⊨ H := ⟨fun s hs => (truth s).mpr hs⟩
    apply Theory.isSatisfiable_of_isSatisfiable_onTheory (L.lhomWithConstants ι)
    exact (Theory.Model.isSatisfiable (T := H) (TermModel.Carrier H)).mono sub
  · rintro ⟨M⟩ h
    exact provesSound h M

/-- The deduction theorem yields double negation from a refutation. -/
private theorem consistent_insert_not (T : L.Theory) (s : L.Sentence)
    (h : ¬ Proves T s) : Consistent (insert s.not T) := by
  intro refute
  have dne : Derives T ((asNamed s).not.not.imp (asNamed s)) :=
    ⟨.taut (k := 1) (.imp (.imp (.imp (.atom 0) .falsum) .falsum) (.atom 0))
      (fun _ => asNamed s) (fun _ => Classical.byContradiction)⟩
  exact h (dne.mp (deduction s.not refute))

/-- Soundness and strong completeness for arbitrary sets of sentences. -/
theorem strongCompleteness (T : L.Theory) (s : L.Sentence) : Proves T s ↔ T ⊨ᵇ s := by
  constructor
  · exact fun h => Theory.models_sentence_iff.mpr fun M => provesSound h M
  · rw [Theory.models_iff_not_satisfiable, Set.union_singleton]
    intro h
    by_contra hn
    exact h ((consistent_iff_isSatisfiable _).mp (consistent_insert_not T s hn))

end JointFoundations.FND03
