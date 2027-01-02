import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Relativize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CanonicalOrder

universe u
namespace PC2D1.FND06.Constructible
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes

/-- No base set. The successor operation uses the trace of r as a unary predicate. -/
def relativeL {M : Type u} [Nonempty M] (E : M → M → Prop) (P : Programs) (r : M) : Set M :=
  {x | ∃ i m, level E P false true r i m ∧ E x m}

namespace Expected
def classType := ∀ {M : Type u} [Nonempty M], (M → M → Prop) → Programs → M → Set M

/-- Agreement includes the set satisfaction tables and the levels even for
the finite fragment. For ZF submodels the local order graphs agree as well.
Laws specifies initial segments, least presentations and their comparison. -/
def construction : Prop :=
  ∃ (P : Programs) (T : Finset L.Sentence) (q c : Form (Fin 3)), (T : L.Theory) ⊆ Core.ZF ∧
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZF →
    (∀ (S : Set M) [Nonempty S], Down E S → Models (sub E S) T → Agreement E S P) ∧
    (∀ (S : Set M) [Nonempty S], Down E S → SetTheory.models (sub E S) Core.ZF →
      ∀ r i : S, isOrdSet E i.val → ∃ m w : S,
        level (sub E S) P false true r i m ∧ level E P false true r.val i.val m.val ∧
        At (sub E S) true r q i w ∧ At E true r.val q i.val w.val) ∧
    ∀ o, leastInductive E o →
      (∃ D : Machine E o, D.Laws ∧ D.represents P ∧ D.codeSets) ∧
      ∀ r, setIncl E r o →
        HierarchyLaws E P false true r ∧
        Core.innerModel E Core.ZFC (relativeL E P r) ∧ r ∈ relativeL E P r ∧
        (voidSet E r → relativeL E P r = {x | Core.satisfies E (Core.Constructible.inL P ()) (fun _ => x)}) ∧
        Laws E P true r q c ∧
        ∀ s, (∀ x, E x s → x ∈ relativeL E P r) → Well E s (At E true r c)

end Expected
end PC2D1.FND06.Constructible
