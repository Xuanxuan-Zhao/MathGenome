import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Metatheory
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Relativize

open FirstOrder FirstOrder.Language JointFoundations.FND02
universe w

namespace JointFoundations.FND02.Core

/-- A single set witnesses all the guarded sentences. Even the empty
fragment requires that this set have a member. -/
noncomputable def fragmentSentence (Φ : Finset L.Sentence) : L.Sentence :=
  exist (exist (mem none (some none)) ⊓
    Formula.iInf (fun p : Φ => translate (mem none (some none)) some p.val))

end JointFoundations.FND02.Core

namespace Specs.JointFoundations.FND02
open JointFoundations.FND02.Core

def fragmentSentence_type := Finset L.Sentence → L.Sentence
noncomputable def fragmentSentence_value : fragmentSentence_type :=
  fun Φ => exist (exist (mem none (some none)) ⊓
    Formula.iInf (fun p : Φ => translate (mem none (some none)) some p.val))

def fragmentSentence_iff_type : Prop :=
  ∀ {M : Type w} (E : M → M → Prop) (Φ : Finset L.Sentence),
    truth E (fragmentSentence Φ) default ↔
      ∃ a : M, (∃ x, E x a) ∧ ∀ p ∈ Φ, inside E {x | E x a} p default

def fragmentTransfer_type : Prop :=
  ∀ S T : L.Theory, Core.Con S →
    (∀ Φ : Finset L.Sentence, (Φ : L.Theory) ⊆ T →
      Core.entails S (fragmentSentence Φ)) → Core.Con T

end Specs.JointFoundations.FND02
