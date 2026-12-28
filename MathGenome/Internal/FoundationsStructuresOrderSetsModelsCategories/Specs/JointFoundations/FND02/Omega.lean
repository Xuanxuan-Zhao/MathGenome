import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Graphs

universe w
namespace JointFoundations.FND02.Core.Omega
variable {M : Type w} (E : M → M → Prop)

def voidSet (z : M) := ∀ x, ¬ E x z
def nextSet (x y : M) := ∀ t, E t y ↔ E t x ∨ t = x
def incl (x y : M) := ∀ t, E t x → E t y
def transSet (x : M) := ∀ t, E t x → incl E t x
def inductiveSet (a : M) := (∃ z, E z a ∧ voidSet E z) ∧
  ∀ x, E x a → ∃ y, E y a ∧ nextSet E x y
def leastInductive (o : M) := inductiveSet E o ∧ ∀ a, inductiveSet E a → incl E o a
def finiteSeq (a n f : M) := graphOn E f n ∧ ∀ i y, graphValue E f i y → E y a
def appended (f n y g : M) := ∀ z, E z g ↔ E z f ∨ kuratowski E n y z

variable [Nonempty M] {k : ℕ}
-- A nonempty history has domain i and determines the value at i.
def historyRec (p : Form (Option (Option (Fin k)))) (v : Fin k → M) (a d f : M) :=
  graphOn E f d ∧ ∀ i, E i d → ∃ y, graphValue E f i y ∧
    ∃ r, isRestriction E f i r ∧
      ((voidSet E i ∧ y = a) ∨ (¬ voidSet E i ∧ instanceRel E p v r y))

end JointFoundations.FND02.Core.Omega

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
namespace Specs.JointFoundations.FND02

def omegaExists_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∃! o, leastInductive E o ∧ ∀ I, inductiveSet E I →
    ∀ x, E x o ↔ ∀ b, incl E b I → inductiveSet E b → E x b

def omegaInduction_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, leastInductive E o → ∀ c : ClassCode M,
  (∀ z, voidSet E z → z ∈ classSet E c) →
  (∀ x y, E x o → nextSet E x y → x ∈ classSet E c → y ∈ classSet E c) →
  ∀ x, E x o → x ∈ classSet E c

def omegaOrder_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, leastInductive E o → transSet E o ∧
  ∀ n, E n o → transSet E n ∧ ¬ E n n ∧
    (voidSet E n ∨ ∃ i, E i o ∧ nextSet E i n) ∧
    (∀ m, E m o → E m n ∨ m = n ∨ E n m) ∧
    ∃ s, E s o ∧ nextSet E n s ∧ ∀ m, E m o → (E n m ↔ s = m ∨ E s m)

def finiteSequences_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, leastInductive E o → ∀ a,
  (∃! S, ∀ f, E f S ↔ ∃ n, E n o ∧ finiteSeq E a n f) ∧
  ∀ n, E n o → (∃! P, ∀ f, E f P ↔ finiteSeq E a n f) ∧
  ∀ f, finiteSeq E a n f →
    (∀ m, graphOn E f m → m = n) ∧
    (∀ m, incl E m n → E m o → ∃! r, isRestriction E f m r ∧ finiteSeq E a m r) ∧
    ∀ y, E y a → ∀ s, nextSet E n s → ∃! g, appended E f n y g ∧ finiteSeq E a s g

def omegaRecursion_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, leastInductive E o → ∀ {k : ℕ} (p : Form (Option (Option (Fin k)))) (v : Fin k → M) (a : M),
  (∀ i, E i o → ¬ voidSet E i → ∀ r, graphOn E r i → ∃! y, instanceRel E p v r y) →
  (∀ n, E n o → ∃! f, historyRec E p v a n f) ∧
  (∃! F, historyRec E p v a o F) ∧
  ∃ A F, (∀ f, E f A ↔ ∃ n, E n o ∧ historyRec E p v a n f) ∧
    (∀ z, E z F ↔ ∃ f, E f A ∧ E z f) ∧ historyRec E p v a o F ∧
    ∀ n f, E n o → historyRec E p v a n f → isRestriction E F n f

end Specs.JointFoundations.FND02
