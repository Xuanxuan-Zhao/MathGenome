import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalStages
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CopyCut

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.InternalCuts
open InternalIteration
variable {M : Type u} (E : M → M → Prop)

/-- A cumulative hierarchy calculation in the transitive class S. -/
def Level (S : M → Prop) (a A : M) :=
  S a ∧ S A ∧ isOrdSet E a ∧
  ∃ d H, S d ∧ S H ∧ Next E a d ∧ graphOn E H d ∧ graphValue E H a A ∧
    ∀ i U, graphValue E H i U → ∀ x, E x U ↔
      S x ∧ ∃ j W, E j i ∧ graphValue E H j W ∧ setIncl E x W

/-- Uncountable regular cardinal, testing only maps belonging to S. -/
def Regular (S : M → Prop) (o a : M) :=
  S a ∧ isOrdSet E a ∧ E o a ∧
  (∃ h : S a, isInitial (fun x y : Subtype S => E x.val y.val) ⟨a,h⟩) ∧
  ∀ d f, E d a → S f → Into E f d a → ∃ b, E b a ∧ Into E f d b

def Successor (S : M → Prop) (r s : M) :=
  ∃ (h : S r) (w : S s),
    isSuccessorCardinal (fun x y : Subtype S => E x.val y.val) ⟨r,h⟩ ⟨s,w⟩

/-- Local choice and collection on the critical point and separation.
The two closure clauses keep all subsets and binary relations in the
ambient class S on objects of the cut. -/
def Fragment (S : M → Prop) (B k : M) :=
  transSet E B ∧ (∀ a x, E a B → S x → setIncl E x a → E x B) ∧
  (∀ a b e, E a B → E b B → S e → CopyCut.RelationOn E a b e → E e B) ∧
  ∃ hk : E k B,
    letI : Nonempty {x // E x B} := ⟨⟨k,hk⟩⟩
    let R := fun x y : {x // E x B} => E x.val y.val
    CopyCut.Instances R ⟨k,hk⟩ ∧
    ∀ n (p : Form (Option (Fin n))), Core.satisfies R (Core.separation p) default

def CollapseRoom (B r : M) :=
  ∃ hr : E r B,
    let R := fun x y : {x // E x B} => E x.val y.val
    let a : {x // E x B} := ⟨r,hr⟩
    ∀ e, Core.Recursion.minimalProperty R a e →
      Core.Collapse.extensional (fun x => R x a) (graphValue R e) →
      ∃ T f, Core.Collapse.setIso R a e T f ∧
        Core.Collapse.equation R (fun x => R x a) (graphValue R e) (graphValue R f)

/-- The row at supplier i contains its height and level, the complete
name collapse, the uncut set ultrapower and the edge map. -/
def Row (D i β B C U J : M) :=
  ∃ x y z w, graphValue E D i x ∧ kuratowski E β y x ∧ kuratowski E B z y ∧
    kuratowski E C w z ∧ kuratowski E U J w

structure LocalStep (o t i j b k r g β B γ P δ Q C U J : M) : Prop where
  supplier : Fragment E (Domain E o t i) B k
  parent : Fragment E (Domain E o t b) P k
  room : E g B ∧ E r B ∧ ∃ s, Successor E (Domain E o t i) r s ∧ E s β
  collapses : CollapseRoom E B r
  shared : ∃ l A, isOrdSet E l ∧ E k l ∧ (∀ x, E x l → ∃ y, E y l ∧ E x y) ∧
    Level E (fun x => E x B) l A ∧ Level E (fun x => E x P) l A
  quotient : InternalIteration.Collapse E P k r g C
  agrees : ∀ f a x, Name E C f a x ↔ Rep E P k r f a ∧ QuotientName E o t i f a x
  range : ∀ x, E x U ↔ ∃ f a, Name E C f a x
  image : ∃ h, Map E o t b j γ h ∧ E δ h ∧ Level E (Domain E o t j) h U
  map : graphOn E J P ∧ ∀ x y, graphValue E J x y ↔ E x P ∧ Map E o t b j x y
  strict : E δ U ∧ E r δ ∧ Regular E (fun x => E x U) o δ ∧ Level E (fun x => E x U) δ Q
  common : ∃ A, Level E (fun x => E x B) r A ∧ Level E (fun x => E x Q) r A

structure Diagram (o t D : M) : Prop where
  graph : graphOn E D o
  rows : ∀ i, E i o → ∃ β B C U J, Row E D i β B C U J
  levels : ∀ i β B C U J, Row E D i β B C U J →
    Regular E (Domain E o t i) o β ∧ Level E (Domain E o t i) β B
  decrease : ∀ i j β B C U J δ Q F W K, Ancestor E o t i j → i ≠ j →
    Row E D i β B C U J → Row E D j δ Q F W K → ∃ y, Map E o t i j β y ∧ E δ y
  steps : ∀ i j b k r g β B C U J γ P F W K δ Q G X L,
    E i o → Next E i j → Active E t i b k r g →
    Row E D i β B C U J → Row E D b γ P F W K → Row E D j δ Q G X L →
    LocalStep E o t i j b k r g β B γ P δ Q C U J

namespace Expected
def truncate : Prop :=
  ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
    ∀ o, Omega.leastInductive r o → ∀ t, OmegaTree r o t →
    (∀ i, r i o → ∃ b k s g, Active r t i b k s g) →
    Descent r o t → ∃ D, Diagram r o t D
end Expected
end PC2D1.FND06.InternalCuts
