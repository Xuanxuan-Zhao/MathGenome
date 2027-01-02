import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalStages
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BranchLimit

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.InternalBranchCodes
open InternalIteration
variable {M : Type u} (E : M → M → Prop)

def Unbounded (o B : M) := ∀ i, E i o → ∃ j, E j B ∧ E i j

def Increasing (_o f : M) :=
  ∀ i j x y, E i j → graphValue E f i x → graphValue E f j y → E x y

def Labels (o t B : M) :=
  ∃ f a, Into E f o B ∧ Increasing E o f ∧ graphOn E a o ∧
    (∀ k, E k o → ∃ i x, graphValue E f i x ∧ E k x) ∧
    (∀ i x y, graphValue E f i x → graphValue E a i y →
      Domain E o t x y ∧ isOrdSet E y) ∧
    ∀ i j x y b c, Next E i j → graphValue E f i x → graphValue E f j y →
      graphValue E a i b → graphValue E a j c → ∃ d, Map E o t x y b d ∧ E c d

def Common (o t B i j a b : M) (R : M → M → Prop) :=
  ∃ l x y, E l B ∧ Map E o t i l a x ∧ Map E o t j l b y ∧ R x y

structure Presents [Nonempty M] (o t B : M) (W : BranchLimit.Clock E)
    (n : W.I → M) (C : BranchLimit.Branch W) : Prop where
  clock : W.o = o
  coded : W.Coded n
  order : ∀ i j, i < j ↔ E (n i) (n j)
  range : ∀ x, E x B ↔ ∃ i, n i = x
  domain : ∀ i x, x ∈ C.S i ↔ Domain E o t (n i) x
  maps : ∀ {i j} (h : i ≤ j) (x : C.M i) y,
    Map E o t (n i) (n j) x.val y ↔ y = (C.j h x).val
  tests : ∀ i j (x : C.M i) (y : C.M j),
    (C.ι i x = C.ι j y ↔ Common E o t B (n i) (n j) x.val y.val Eq) ∧
    (C.edge (C.ι i x) (C.ι j y) ↔ Common E o t B (n i) (n j) x.val y.val E)
  bad : Bad E o t B ↔ C.Bad
  labels : C.Bad ↔ C.Labels

def Frequent (o t : M) :=
  ∀ i, E i o → ∃ j b k r g, E j o ∧ E i j ∧ Active E t j b k r g

def Block (f l i x : M) :=
  ∃ a b, graphValue E f i a ∧ graphValue E l i b ∧ Le E a x ∧ Le E x b

def Decreases (o t F : M) :=
  graphOn E F o ∧
  (∀ i a, graphValue E F i a → Domain E o t i a ∧ isOrdSet E a) ∧
  ∀ i j a b, Ancestor E o t i j → i ≠ j → graphValue E F i a → graphValue E F j b →
    ∃ x, Map E o t i j a x ∧ E b x

structure Contracts (o t s f l : M) : Prop where
  nice : OmegaTree E o s
  unpadded : ∀ i, E i o → ¬ Pad E s i
  first : Into E f o o
  last : Into E l o o
  initial : ∀ z, Zero E z → graphValue E f z z
  bounds : ∀ i a b, graphValue E f i a → graphValue E l i b → Le E a b
  adjacent : ∀ i j a b, Next E i j → graphValue E l i a → graphValue E f j b → Next E a b
  cover : ∀ x, E x o → ∃! i, Block E f l i x
  pads : ∀ i x b, Block E f l i x → graphValue E l i b → E x b → Pad E t x
  active : ∀ i x p k r g, graphValue E l i x →
    (Active E s i p k r g ↔ ∃ b, Active E t x b k r g ∧ Block E f l p b)
  domains : ∀ i x, Block E f l i x → ∀ y, Domain E o s i y ↔ Domain E o t x y
  ancestry : ∀ i j x y, graphValue E f i x → graphValue E f j y →
    (Ancestor E o s i j ↔ Ancestor E o t x y)
  maps : ∀ i j x y, graphValue E f i x → graphValue E f j y →
    ∀ a b, Map E o s i j a b ↔ Map E o t x y a b
  liftBranch : ∀ B, Cofinal E o s B → ∃ A, Cofinal E o t A ∧
    (∀ x, E x A ↔ ∃ i y, E i B ∧ graphValue E f i y ∧ Ancestor E o t x y) ∧
    (¬ Bad E o s B → ¬ Bad E o t A)
  restrict : ∀ F, Decreases E o t F → ∃ G, Decreases E o s G ∧
    ∀ i x a, graphValue E f i x → (graphValue E G i a ↔ graphValue E F x a)

namespace Expected
def branch : Prop :=
  ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
  ∀ o, Omega.leastInductive r o → ∀ t, OmegaTree r o t → ∀ B, Cofinal r o t B →
    (∃ W n C, Presents r o t B W n C) ∧
    (Bad r o t B ↔ Labels r o t B) ∧
    ∀ A, setIncl r A B → Unbounded r o A → (Bad r o t A ↔ Bad r o t B)

def pads : Prop :=
  ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
  ∀ o, Omega.leastInductive r o → ∀ t, OmegaTree r o t →
    (Frequent r o t → ∃ s f l, Contracts r o t s f l) ∧
    (¬ Frequent r o t → (∃ a B, r a o ∧ (∀ i, r i o → Le r a i → Pad r t i) ∧
      (∀ i, r i B ↔ Ancestor r o t i a ∨ (r i o ∧ Le r a i)) ∧
      Cofinal r o t B ∧ ¬ Bad r o t B) ∧ ¬ Descent r o t)
end Expected
end PC2D1.FND06.InternalBranchCodes
