import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CanonicalOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CollapseMeasure

universe w
namespace JointFoundations.FND02.Core.Condensation
open Omega Truth Collapse Constructible Canonical OrdinalRec Codes
variable {M : Type w} [Nonempty M] (E : M → M → Prop) (P : Programs)

/-- The two sequences through θ, including their final entries. -/
def Sequences (q : Form (Fin 3)) (U θ F G : M) :=
  ∃ d, nextSet E θ d ∧ graphOn E F d ∧ graphOn E G d ∧
    ∀ i, E i d → (∀ m, graphValue E F i m ↔ level E P false true U i m) ∧
      ∀ r, graphValue E G i r ↔ At E true U q i r

def Restricted (U Y m : M) :=
  ∃ n e s r a, (∀ x, E x n ↔ E x Y ∧ E x m) ∧
    (∀ x y, E x n → E y n → (graphValue E e x y ↔ E x y)) ∧
    (∀ x, E x s ↔ E x n ∧ E x U) ∧
    (∀ x y, E x m → E y m → (graphValue E r x y ↔ E x y)) ∧
    (∀ x, E x a ↔ E x m ∧ E x U) ∧
    satisfies E (inclusion P true 0 1 2 3 4 5) ![n,e,s,m,r,a]

def Maps (f : M) (p t : Presentation M) :=
  graphValue E f p.code t.code ∧ graphValue E f p.arity t.arity ∧
  graphValue E f p.tuple t.tuple

def Transfer (U Y f m r n s : M) :=
  (∀ x, E x Y → (∃ p, Presents E P true U m x p) →
    ∃ p t, Maps E f p t ∧ Least E P true U m r x p) ∧
  (∀ p t, Maps E f p t →
    (∀ x y, graphValue E f x y →
      (Presents E P true U m x p ↔ Presents E P true U n y t) ∧
      (Least E P true U m r x p ↔ Least E P true U n s y t)) ∧
    (∀ x, Presents E P true U m x p → E x Y)) ∧
  ∀ y t, Presents E P true U n y t →
    ∃ x p, graphValue E f x y ∧ Maps E f p t ∧ Presents E P true U m x p

def Result (q : Form (Fin 3)) (U θ Y f : M) :=
  ∀ i, E i Y → E i θ ∨ i = θ →
    ∀ m r, level E P false true U i m → At E true U q i r →
    ∃ j n s, graphValue E f i j ∧ graphValue E f m n ∧ graphValue E f r s ∧
      level E P false true U j n ∧ At E true U q j s ∧
      (¬ voidSet E m → Restricted E P U Y m ∧ Transfer E P U Y f m r n s)

def Assertion (q : Form (Fin 3)) :=
  ∀ k U θ Θ A Y e a F G, normalMeasure E k U →
    isOrdSet E θ → limitAt E θ → E k Θ →
    satisfies E (regularCardinal ()) (fun _ => Θ) →
    (∃ R V, hierarchy E R V ∧ V Θ A) →
    Sequences E P q U θ F G →
    E k Y → E U Y → E θ Y → E F Y → E G Y →
    (∀ x y, E x Y → E y Y → (graphValue E e x y ↔ E x y)) →
    (∀ x y, E x A → E y A → (graphValue E a x y ↔ E x y)) →
    satisfies E (inclusion P false 0 1 2 3 4 5) ![Y,e,Y,A,a,A] →
    (setIncl E k Y ∨ ∃ b, E b U ∧ ∀ x, E x b ↔ E x Y ∧ E x k) →
    ∃ B f, setIso E Y e B f ∧
      equation E (fun x => E x Y) (graphValue E e) (graphValue E f) ∧
      Result E P q U θ Y f

end JointFoundations.FND02.Core.Condensation

open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Omega JointFoundations.FND02.Core.Canonical
open JointFoundations.FND02.Codes
open JointFoundations.FND02.Core.Truth
namespace Specs.JointFoundations.FND02

def measureCondensation_type : Prop :=
  ∃ (P : Programs) (q c : Form (Fin 3)),
    ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
      (∀ o, leastInductive E o → ∃ D : Machine E o, D.Laws ∧ D.represents P ∧ D.codeSets) ∧
      (∀ U, Laws E P true U q c) ∧
      (satisfies E choiceAx default → Condensation.Assertion E P q)

end Specs.JointFoundations.FND02
