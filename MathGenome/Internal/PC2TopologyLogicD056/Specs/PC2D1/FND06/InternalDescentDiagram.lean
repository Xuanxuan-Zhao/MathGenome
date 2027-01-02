import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCuts
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Hulls

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes
universe u
namespace PC2D1.FND06.InternalDescentDiagram
open InternalIteration InternalCuts
variable {M : Type u} (E : M → M → Prop)

def Membership (A e : M) :=
  StructureOK E false A e A ∧ ∀ x y, graphValue E e x y ↔ E x A ∧ E y A ∧ E x y

/-- A graph preserving satisfaction, including codes and assignments of V. -/
def Embedding {o : M} (I : Machine E o) (A B f : M) :=
  Into E f A B ∧ ∃ a b R S, Membership E A a ∧ Membership E B b ∧
    Graph I false A a A R ∧ Graph I false B b B S ∧
    ∀ s, Into E s o A → ∃ t, Into E t o B ∧
      (∀ i x y, graphValue E s i x → graphValue E f x y → graphValue E t i y) ∧
      ∀ c, I.accepts false I.ops.zero c →
        (Holds E R c.val s I.ops.zero.val ↔ Holds E S c.val t I.ops.zero.val)

def Instances (A B f : M) :=
  ∀ n (p : TupleForm n) (s : Fin n → {x // E x A}) (t : Fin n → {x // E x B}),
    (∀ i, graphValue E f (s i).val (t i).val) →
    (Core.truth (fun x y => E x.val y.val) p s ↔ Core.truth (fun x y => E x.val y.val) p t)

def Closed (o A : M) := ∀ f, Into E f o A → E f A

def Counted (o A f : M) :=
  E f A ∧ ∃ h, E h A ∧ Into E h o f ∧ ∀ x, E x f → ∃ i, graphValue E h i x

def Target {o : M} (I : Machine E o) (A P f : M) :=
  Core.transSet E P ∧ Closed E o P ∧ Embedding E I A P f ∧ Counted E o P f

structure StepData {o : M} (I : Machine E o) (k r g β A P d Q C U J : M) : Prop where
  supplier : Fragment E (fun x => E x A) A k
  parent : Fragment E (fun x => E x P) P k
  legal : Legal E (fun x => E x A) (fun x => E x P) o k r g
  margin : E g A ∧ E r A ∧ ∃ s, Successor E (fun x => E x A) r s ∧ E s β
  room : CollapseRoom E A r
  small : ∃ l X, isOrdSet E l ∧ E k l ∧ (∀ x, E x l → ∃ y, E y l ∧ E x y) ∧
    Level E (fun x => E x A) l X ∧ Level E (fun x => E x P) l X
  quotient : InternalIteration.Collapse E P k r g C
  names : ∀ f a, Rep E P k r f a ↔ ∃! x, Name E C f a x
  seeds : ∃ f, E f P ∧ graphOn E f k ∧ (∀ x, E x k → graphValue E f x x) ∧
    ∀ a, E a r → Name E C f a a
  range : Core.transSet E U ∧ ∀ x, E x U ↔ ∃ f a, Name E C f a x
  constants : ∀ x y, graphValue E J x y ↔ E x P ∧
    ∃ f, Name E C f k y ∧ ∀ i, E i k → graphValue E f i x
  elementary : Embedding E I P U J
  cut : E d U ∧ E r d ∧ Regular E (fun x => E x U) o d ∧ Level E (fun x => E x U) d Q
  common : ∃ X, Level E (fun x => E x A) r X ∧ Level E (fun x => E x Q) r X

/-- t and D are the collapsed tree and row graph. The height in row i+1
is the cut in the full ultrapower recorded in row i. -/
structure Data {o : M} (I : Machine E o) (t D : M) : Prop where
  tree : graphOn E t o
  graph : graphOn E D o
  rows : ∀ i, E i o → ∃ b k r g β A C U J,
    Active E t i b k r g ∧ Le E b i ∧ Row E D i β A C U J ∧ Core.transSet E A ∧ injectsInto E A o
  steps : ∀ i j b k r g β A C U J γ P F W K d Q G X L,
    E i o → Next E i j → Active E t i b k r g →
    Row E D i β A C U J → Row E D b γ P F W K → Row E D j d Q G X L →
    StepData E I k r g β A P d Q C U J
  jumps : ∀ i b k r g a l s h, E i o → E b i → Active E t i b k r g →
    Active E t b a l s h → E k s
  earlier : ∀ i j b k r g a l s h β A C U J γ B F W K,
    E j o → E i j → Active E t i b k r g → Active E t j a l s h →
    Row E D i β A C U J → Row E D j γ B F W K → E r s ∧ E r B ∧
    ∃ X, Level E (fun x => E x A) r X ∧ Level E (fun x => E x B) r X

variable [Nonempty M]

structure Reduction {o : M} (I : Machine E o) (p : Programs) (t D v H T q u G : M) : Prop where
  rank : Bound E v ∧ Core.transSet E v
  hull : ∃ e, Membership E v e ∧ Hull.Elementary I p H v e
  size : injectsInto E H o
  contains : E t H ∧ E D H ∧ E o H ∧ setIncl E o H
  collapse : ∃ a, Membership E H a ∧ Core.Collapse.setIso E H a T q ∧
    Core.Collapse.equation E (fun x => E x H) (graphValue E a) (graphValue E q)
  fixed : graphValue E q o o ∧ ∀ i, E i o → graphValue E q i i
  images : graphValue E q t u ∧ graphValue E q D G
  diagram : Data E I u G
  lifts : ∀ i β A C U J, Row E G i β A C U J →
    ∃ γ B F W K f, Row E D i γ B F W K ∧ graphValue E q γ β ∧
      graphValue E q B A ∧ graphValue E q F C ∧ graphValue E q W U ∧ graphValue E q K J ∧
      Embedding E I A B f ∧ (∀ x y, graphValue E f x y ↔ E x A ∧ graphValue E q y x) ∧
      (Zero E i → Level E (fun _ => True) γ B ∧ Regular E (fun _ => True) o γ ∧ Target E I A B f)

namespace Expected
def collapse : Prop :=
  ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
    ∀ o, leastInductive r o → ∀ t, OmegaTree r o t →
    (∀ i, r i o → ∃ b k s g, Active r t i b k s g) →
    Descent r o t → ∃ D, Diagram r o t D ∧
      ∃ (I : Machine r o) (p : Programs), I.Laws ∧ I.represents p ∧
        (∀ A B f, Embedding r I A B f → Instances r A B f) ∧
        ∃ v H T q u G, Reduction r I p t D v H T q u G
end Expected
end PC2D1.FND06.InternalDescentDiagram
