import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Constructible
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Hulls

universe u
namespace PC2D1.FND06.CountableLevels
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible

variable {M : Type u} [Nonempty M] (E : M → M → Prop) (P : Programs) (o r : M)

/-- Countability in the indicated membership structure. -/
def SmallStages : Prop :=
  ∀ i m, level E P false true r i m → injectsInto E i o → injectsInto E m o

/-- A limit witness, with the real already an element of that level. -/
def RealStages : Prop :=
  ∀ x, setIncl E x o → ∃ i m, isOrdSet E i ∧ OrdinalRec.limitAt E i ∧
    injectsInto E i o ∧ level E P false true r i m ∧ E x m

/-- A set bijection in the model, comparing reals by the canonical class formula. -/
def RealOrder (c : Form (Fin 3)) : Prop :=
  ∃ a k f, (∀ x, E x a ↔ setIncl E x o) ∧ isSuccessorCardinal E o k ∧
    graphOn E f a ∧ Collapse.iso E (fun x => E x a) (At E true r c)
      (fun z => E z k) (graphValue E f)

/-- Only the last clause refers to countability in the Lean metatheory.
The ambient model can itself be nonstandard. -/
def StageBounds : Prop :=
  SmallStages E P o r ∧
    (Countable {x // E x o} → ∀ i m, level E P false true r i m →
      injectsInto E i o → Countable {x // E x m})

def InClass (q c : Form (Fin 3)) (S : Set M) [Nonempty S] (w a : S) : Prop :=
  let I := sub E S
  leastInductive I w ∧ setIncl I a w ∧
    (∀ x, x ∈ relativeL I P a) ∧ Laws I P true a q c ∧
    StageBounds I P w a ∧ RealStages I P w a ∧ RealOrder I w a c

namespace Expected

def countableLevels : Prop :=
  ∃ (P : Programs) (T : Finset L.Sentence) (q c : Form (Fin 3)), (T : L.Theory) ⊆ Core.ZF ∧
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (∀ (S : Set M) [Nonempty S], Down E S → Models (sub E S) T → Agreement E S P) ∧
    ∀ o, leastInductive E o → ∀ r, setIncl E r o →
      let S := relativeL E P r
      Core.innerModel E Core.ZFC S ∧ Laws E P true r q c ∧
      (Core.satisfies E Core.choiceAx default → StageBounds E P o r) ∧
      ∃ (_ : Nonempty S) (w a : S), w.val = o ∧ a.val = r ∧ InClass E P q c S w a

end Expected
end PC2D1.FND06.CountableLevels
