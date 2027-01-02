import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Recursion

universe u
namespace PC2D1.FND06.InternalTrees
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Omega JointFoundations.FND02.Core.Recursion

variable {M : Type u} (E : M → M → Prop)

/-- Agreement of graphs on the ordinal n. -/
def Agree (x y n : M) : Prop :=
  ∀ i, E i n → ∀ a, graphValue E x i a ↔ graphValue E y i a

def Enumeration (o e : M) : Prop :=
  graphOn E e o ∧
  (∀ i s, graphValue E e i s → ∃ n, E n o ∧ finiteSeq E o n s ∧ incl E n i) ∧
  (∀ n, E n o → ∀ s, finiteSeq E o n s → ∃! i, graphValue E e i s) ∧
  ∀ i j s t m n, graphValue E e i s → graphValue E e j t →
    graphOn E s m → graphOn E t n → E m n → Agree E s t m → E i j

/-- D may be any set of streams on X, in particular the full power or
the body of a game tree. F is an arbitrary parameter, closed relative
to D times Baire space, expressed using the synchronized cylinder basis. -/
def ClosedOn (o X D F : M) : Prop :=
  (∀ x, E x D → finiteSeq E X o x) ∧
  (∀ z, E z F → ∃ x, E x D ∧ ∃ y, finiteSeq E o o y ∧ kuratowski E x y z) ∧
  ∀ x, E x D → ∀ y, finiteSeq E o o y →
    (∀ n, E n o → ∃ a b, graphValue E F a b ∧ Agree E x a n ∧ Agree E y b n) →
    graphValue E F x y

def Node (o F x s : M) : Prop :=
  ∃ n, E n o ∧ finiteSeq E o n s ∧
    ∃ a b, graphValue E F a b ∧ Agree E x a n ∧ Agree E s b n

def Tree (o T : M) : Prop :=
  ∀ s, E s T → ∃ n, E n o ∧ finiteSeq E o n s ∧
    ∀ m, E m n → ∀ t, finiteSeq E o m t → Agree E t s m → E t T

def Branch (o T y : M) : Prop :=
  finiteSeq E o o y ∧ ∀ n, E n o → ∃ s, E s T ∧ graphOn E s n ∧ Agree E s y n

def KB (s t : M) : Prop :=
  ∃ m n, graphOn E s m ∧ graphOn E t n ∧
    ((E n m ∧ Agree E s t n) ∨
      ∃ k, E k m ∧ E k n ∧ Agree E s t k ∧
        ∃ a b, graphValue E s k a ∧ graphValue E t k b ∧ E a b)

def Before (e T i j : M) : Prop :=
  ∃ s t, graphValue E e i s ∧ graphValue E e j t ∧
    ((E s T ∧ E t T ∧ KB E s t) ∨ (¬ E t T ∧ (E s T ∨ E i j)))

def Orders (o e T R : M) : Prop :=
  (∀ z, E z R ↔ ∃ i j, kuratowski E i j z ∧ Before E e T i j) ∧
  (∀ i, E i o → ¬ graphValue E R i i) ∧
  (∀ i j k, graphValue E R i j → graphValue E R j k → graphValue E R i k) ∧
  (∀ i, E i o → ∀ j, E j o → i ≠ j → graphValue E R i j ∨ graphValue E R j i) ∧
  (minimalProperty E o R ↔ ¬ ∃ y, Branch E o T y)

def Assignment (o e D F U V : M) : Prop :=
  graphOn E U D ∧ graphOn E V D ∧
  (∀ x, E x D → ∀ T R, graphValue E U x T → graphValue E V x R →
    (∀ s, E s T ↔ Node E o F x s) ∧ Tree E o T ∧
    (∀ y, Branch E o T y ↔ graphValue E F x y) ∧ Orders E o e T R ∧
    (minimalProperty E o R ↔ ¬ ∃ y, graphValue E F x y)) ∧
  ∀ x y R S, graphValue E V x R → graphValue E V y S →
    ∀ n, E n o → Agree E x y n → ∀ i, E i n → ∀ j, E j n →
      (graphValue E R i j ↔ graphValue E S i j)

namespace Expected
def enumeration : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
    ∀ o, leastInductive E o → ∃ e, Enumeration E o e

def construction : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
    ∀ o, leastInductive E o → ∀ e, Enumeration E o e →
    ∀ X D F, ClosedOn E o X D F → ∃ U V, Assignment E o e D F U V
end Expected
end PC2D1.FND06.InternalTrees
