import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.QE

open FirstOrder FirstOrder.Language
namespace JointFoundations.FND03.StrictOrder
inductive Symbol : ℕ → Type
  | lt : Symbol 2

def L : Language := ⟨fun _ => Empty, Symbol⟩
def R : L.Relations 2 := Symbol.lt

def compareAx : L.Sentence :=
  ∀' ∀' (∼(R.boundedFormula₂ (&0) &1) ⟹ ∼(R.boundedFormula₂ (&1) &0) ⟹ (&0 =' &1))

def linear : L.Theory := {R.irreflexive, R.transitive, compareAx}

def above : L.Sentence := ∀' ∃' (R.boundedFormula₂ (&0) &1)
def below : L.Sentence := ∀' ∃' (R.boundedFormula₂ (&1) &0)
def dense : L.Sentence :=
  ∀' ∀' (R.boundedFormula₂ (&0) &1 ⟹ ∃' (R.boundedFormula₂ (&0) &2 ⊓ R.boundedFormula₂ (&2) &1))

def dlo : L.Theory := linear ∪ {above, below, dense}
end JointFoundations.FND03.StrictOrder

namespace Specs.JointFoundations.FND03
open JointFoundations.FND03.StrictOrder
universe w
def namedQE_type : Prop :=
  ∀ C : Type w, EliminatesQuantifiers_value ((L.lhomWithConstants C).onTheory dlo)

def strictOrderResult_type : Prop :=
  dlo.IsComplete ∧ EliminatesQuantifiers_value dlo ∧
    ModelCompletion_value.{0,0,w} linear dlo
end Specs.JointFoundations.FND03
