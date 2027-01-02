import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09a3

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.InternalIteration
variable {M : Type u} (E : M → M → Prop)

/- All set quantifiers range over the interpreting universe. S and P below
are predicate abbreviations substituted at a stage, never quantified classes.
Use with SetTheory.models E Core.ZFC and o the least inductive set. -/
def Zero (x : M) := ∀ z, ¬ E z x
def Next (x y : M) := ∀ z, E z y ↔ E z x ∨ z = x
def Le (x y : M) := E x y ∨ x = y
def Into (f d a : M) := graphOn E f d ∧ ∀ i x, graphValue E f i x → E x a

def Pair (p x y z : M) := ∃ t, kuratowski E x y t ∧ graphValue E p t z

def Coding (p a : M) :=
  isOrdSet E a ∧
  (∀ x y, E x a → E y a → ∃! z, Pair E p x y z) ∧
  (∀ z, E z a → ∃ x y, E x a ∧ E y a ∧ Pair E p x y z) ∧
  (∀ x y z, E x a → E y a → Pair E p x y z → E z a) ∧
  ∀ x y z b c d, E x a → E y a → E b a → E c a →
    Pair E p x y z → Pair E p b c d →
    (z = d ↔ x = b ∧ y = c) ∧
    (E z d ↔ PreExtender.PairBefore E x y b c)

/-- Fold on an initial segment of a graph, also used on infinite sequences. -/
def Fold (p a f n c : M) :=
  Into E c n a ∧ ∀ i, E i n → ∃ x y, graphValue E f i x ∧ graphValue E c i y ∧
    (Zero E i → y = x) ∧
    ∀ j, Next E j i → ∃ z, graphValue E c j z ∧ Pair E p z x y

def Tuple (p a n f y : M) :=
  Into E f n a ∧ ∃ c i, Next E i n ∧ Fold E p a f n c ∧ graphValue E c i y

def Meets (S : M → Prop) (o p a A : M) (R : M → M → Prop) :=
  ∃ f c, S f ∧ S c ∧ Into E f o a ∧ Fold E p a f o c ∧
    ∀ i, E i o → ∃ X y, graphValue E A i X ∧ graphValue E c i y ∧ R X y

def Complete (S : M → Prop) (o p k r g : M) :=
  ∀ A, S A → graphOn E A o → (∀ i X, graphValue E A i X → setIncl E X k) →
    Meets E S o p r A (fun X y => ∃ Y, graphValue E g X Y ∧ E y Y) →
    Meets E S o p k A (fun X y => E y X)

def Binary (p a X : M) (R : M → M → Prop) :=
  ∀ x y z, E x a → E y a → Pair E p x y z → (E z X ↔ R x y)

def Substitution (S : M → Prop) (p a n m f X Y : M) :=
  ∀ t y, S t → Tuple E p a m t y →
    (E y Y ↔ ∃ s x, S s ∧ Tuple E p a n s x ∧ E x X ∧
      ∀ i j z, graphValue E f i j → graphValue E t j z → graphValue E s i z)

def Projection (S : M → Prop) (p a n i X Y : M) :=
  ∀ t y, S t → Tuple E p a n t y →
    (E y Y ↔ ∃ b z w, graphValue E t i b ∧ E z b ∧ Pair E p y z w ∧ E w X)

/-- The last coordinate is the code of all the preceding coordinates.
In left-associated coding this is the diagonal at every positive arity. -/
def Preserves (S : M → Prop) (o p k r g : M) :=
  (∃ d, (∀ X, E X d ↔ S X ∧ setIncl E X k) ∧ graphOn E g d) ∧
  (∀ X Y, graphValue E g X Y → S Y ∧ setIncl E Y r ∧
    ∀ i, E i k → (E i X ↔ E i Y)) ∧
  graphValue E g k r ∧ (∀ i, E i k → graphValue E g i i) ∧
  (∃ X Y, graphValue E g X Y ∧ Binary E p k X Eq ∧ Binary E p r Y Eq) ∧
  (∃ X Y, graphValue E g X Y ∧ Binary E p k X E ∧ Binary E p r Y E) ∧
  ∀ X Y, graphValue E g X Y →
    (∃ A B, graphValue E g A B ∧ (∀ z, E z A ↔ E z k ∧ ¬ E z X) ∧
      (∀ z, E z B ↔ E z r ∧ ¬ E z Y)) ∧
    (∀ U V, graphValue E g U V → ∃ A B, graphValue E g A B ∧
      (∀ z, E z A ↔ E z X ∧ E z U) ∧ (∀ z, E z B ↔ E z Y ∧ E z V)) ∧
    ∀ n, E n o → ¬ Zero E n →
      (∀ m f, E m o → S f → Into E f n m →
        ∃ A B, graphValue E g A B ∧ Substitution E S p k n m f X A ∧
          Substitution E S p r n m f Y B) ∧
      ∀ i, E i n → ∃ A B, graphValue E g A B ∧ Projection E S p k n i X A ∧
        Projection E S p r n i Y B

def Inaccessible (S : M → Prop) (o r : M) :=
  isOrdSet E r ∧ E o r ∧
  (∀ d f, E d r → S f → Into E f d r → ∃ b, E b r ∧ Into E f d b) ∧
  ∀ d, E d r → ¬ ∃ f, S f ∧ graphOn E f r ∧
    (∀ i y, graphValue E f i y → setIncl E y d) ∧
    ∀ i j y, graphValue E f i y → graphValue E f j y → i = j

def Atom (p k g : M) (R : M → M → Prop) (f a h b : M) :=
  ∃ X Y z, graphValue E g X Y ∧ Pair E p a b z ∧ E z Y ∧
    Binary E p k X (fun i j => ∃ x y, graphValue E f i x ∧ graphValue E h j y ∧ R x y)

def Present (S : M → Prop) (p k r g X : M) :=
  ∃ I f a, S I ∧ graphOn E I k ∧ (∀ i, E i k → graphValue E I i i) ∧
    S f ∧ graphOn E f k ∧ E a r ∧
    ∀ h b, S h → graphOn E h k → E b r →
      (Atom E p k g E h b f a ↔ ∃ c, E c X ∧ Atom E p k g Eq h b I c)

def Missing (S : M → Prop) (p k r g d : M) :=
  ∃ X, S X ∧ setIncl E X d ∧ ¬ Present E S p k r g X

def Legal (S P : M → Prop) (o k r g : M) :=
  S k ∧ S r ∧ S g ∧ P k ∧ E k r ∧
  (∀ X, setIncl E X k → (S X ↔ P X)) ∧ Inaccessible E S o r ∧
  ∃ p, S p ∧ Coding E p k ∧ Coding E p r ∧ Preserves E S o p k r g ∧
    Complete E S o p k r g ∧ Missing E S p k r g r ∧
    ∀ d, E d r → ¬ Missing E S p k r g d

/-- An entry is empty for a pad, otherwise (parent,(critical,(support,graph))). -/
def Pad (t i : M) := ∃ z, graphValue E t i z ∧ Zero E z
def Active (t i b k r g : M) :=
  ∃ x y z, graphValue E t i x ∧ kuratowski E b y x ∧ kuratowski E k z y ∧
    kuratowski E r g z
def Parent (t i b : M) := (Pad E t i ∧ b = i) ∨ ∃ k r g, Active E t i b k r g
def Node (o t j : M) := E j o ∧ (Zero E j ∨ ∃ i x, Next E i j ∧ graphValue E t i x)
def Link (t b j : M) := ∃ i, Next E i j ∧ Parent E t i b

/-- Reflexive closure by intersection of all predecessor-closed sets. -/
def Ancestor (o t i j : M) :=
  Node E o t i ∧ Node E o t j ∧ Le E i j ∧
    ∀ A, E j A → (∀ b n, E n A → Le E n j → Link E t b n → E b A) → E i A

/-- V at a nonzero limit height, using V_i = ⋃_{j<i} P(V_j). -/
def Bound (v : M) :=
  ∃ a d H, isOrdSet E a ∧ ¬ Zero E a ∧ (∀ i, E i a → ∃ j, E j a ∧ E i j) ∧
    Next E a d ∧ graphOn E H d ∧ graphValue E H a v ∧
    ∀ i u, graphValue E H i u → ∀ x, E x u ↔
      ∃ j w, E j i ∧ graphValue E H j w ∧ setIncl E x w

def Rep (P k r f a : M) := E f P ∧ graphOn E f k ∧ E a r
def Name (C f a x : M) := ∃ z, kuratowski E f a z ∧ graphValue E C z x

/-- Collapse *all* representatives from the parent cut before truncating
the range. Values of a bounded function have bounded rank. -/
def Collapse (P k r g C : M) :=
  ∃ p d, Coding E p k ∧ Coding E p r ∧
    (∀ z, E z d ↔ ∃ f a, Rep E P k r f a ∧ kuratowski E f a z) ∧ graphOn E C d ∧
    ∀ f a x, Name E C f a x →
      (∀ h b y, Name E C h b y →
        (x = y ↔ Atom E p k g Eq f a h b) ∧ (E x y ↔ Atom E p k g E f a h b)) ∧
      ∀ y, E y x → ∃ h b, Name E C h b y

def Step (t v D i T C : M) :=
  (Pad E t i ∧ graphValue E D i T ∧ Zero E C) ∨
  ∃ b k r g P, Active E t i b k r g ∧ Le E b i ∧ E k v ∧ E r v ∧ E g v ∧
    graphValue E D b P ∧ Collapse E P k r g C ∧
    ∀ x, E x T ↔ E x v ∧ ∃ f a, Name E C f a x

/-- D lists stage cuts through j and U lists collapse graphs before j.
Only entries strictly before j are consulted. -/
def Calculation (t j v D U : M) :=
  Bound E v ∧ (∃ d, Next E j d ∧ graphOn E D d) ∧ graphOn E U j ∧
  (∀ z, Zero E z → graphValue E D z v) ∧
  ∀ i, E i j → ∃ n T C, Next E i n ∧ graphValue E D n T ∧ graphValue E U i C ∧
    Step E t v D i T C

def Domain (o t j x : M) :=
  Node E o t j ∧ ∃ v D U T, Calculation E t j v D U ∧ graphValue E D j T ∧ E x T

def QuotientName (o t i f a x : M) :=
  ∃ j v D U C, Next E i j ∧ Node E o t j ∧ Calculation E t j v D U ∧
    graphValue E U i C ∧ Name E C f a x

def Edge (o t b n x y : M) :=
  ∃ i, Next E i n ∧ ((Pad E t i ∧ b = i ∧ x = y) ∨
    ∃ k r g f, Active E t i b k r g ∧ graphOn E f k ∧
      (∀ z, E z k → graphValue E f z x) ∧ QuotientName E o t i f k y)

/-- A set graph along exactly the interval of the ancestry chain. -/
def Map (o t i j x y : M) :=
  Ancestor E o t i j ∧ ∃ d F,
    (∀ n, E n d ↔ Ancestor E o t i n ∧ Ancestor E o t n j) ∧
    graphOn E F d ∧ graphValue E F i x ∧ graphValue E F j y ∧
    (∀ n z, graphValue E F n z → Domain E o t n z) ∧
    ∀ b n z w, Link E t b n → graphValue E F b z → graphValue E F n w → Edge E o t b n z w

def Mark (t i b k : M) :=
  E b i → ∃ j c l s h, Le E b j ∧ E j i ∧ Active E t j c l s h ∧ E k s ∧
    ∀ m, Le E b m → E m j → Pad E t m

def Nice (o t d : M) :=
  Omega.leastInductive E o ∧ graphOn E t d ∧
  ∀ i, E i d → Pad E t i ∨ ∃ b k r g, Active E t i b k r g ∧ Le E b i ∧
    Legal E (Domain E o t i) (Domain E o t b) o k r g ∧ Mark E t i b k ∧
    ∀ j c l s h, E j i → Active E t j c l s h → E s r

def Finite (o t h : M) := E h o ∧ Nice E o t h
def OmegaTree (o t : M) := Nice E o t o

def Cofinal (o t B : M) :=
  setIncl E B o ∧ (∃ z, Zero E z ∧ E z B) ∧
  (∀ i, E i o → ∃ j, E j B ∧ E i j) ∧
  (∀ i j, E i B → E j B → Ancestor E o t i j ∨ Ancestor E o t j i) ∧
  ∀ i j, E j B → Ancestor E o t i j → E i B

def Tag (F n i a : M) := ∃ z, graphValue E F n z ∧ kuratowski E i a z

def Bad (o t B : M) :=
  ∃ F, graphOn E F o ∧
    (∀ n, E n o → ∃ i a, Tag E F n i a ∧ E i B ∧ Domain E o t i a) ∧
    ∀ n m i j a b, Next E n m → Tag E F n i a → Tag E F m j b →
      ∃ l x y, E l B ∧ Map E o t i l a x ∧ Map E o t j l b y ∧ E y x

def Descent (o t : M) :=
  ∃ F, graphOn E F o ∧
    (∀ i a, graphValue E F i a → Domain E o t i a ∧ isOrdSet E a) ∧
    ∀ i j a b, Ancestor E o t i j → i ≠ j → graphValue E F i a → graphValue E F j b →
      ∃ x, Map E o t i j a x ∧ E b x

namespace Expected
def FiniteType := ∀ {M : Type u}, (M → M → Prop) → M → M → M → Prop
def FiniteValue := @PC2D1.FND06.InternalIteration.Finite.{u}
def OmegaTreeType := ∀ {M : Type u}, (M → M → Prop) → M → M → Prop
def OmegaTreeValue := @PC2D1.FND06.InternalIteration.OmegaTree.{u}
def DomainType := ∀ {M : Type u}, (M → M → Prop) → M → M → M → M → Prop
def DomainValue := @PC2D1.FND06.InternalIteration.Domain.{u}
def MapType := ∀ {M : Type u}, (M → M → Prop) → M → M → M → M → M → M → Prop
def MapValue := @PC2D1.FND06.InternalIteration.Map.{u}
def AncestorType := ∀ {M : Type u}, (M → M → Prop) → M → M → M → M → Prop
def AncestorValue := @PC2D1.FND06.InternalIteration.Ancestor.{u}
def CofinalType := ∀ {M : Type u}, (M → M → Prop) → M → M → M → Prop
def CofinalValue := @PC2D1.FND06.InternalIteration.Cofinal.{u}
def BadType := ∀ {M : Type u}, (M → M → Prop) → M → M → M → Prop
def BadValue := @PC2D1.FND06.InternalIteration.Bad.{u}
def DescentType := ∀ {M : Type u}, (M → M → Prop) → M → M → Prop
def DescentValue := @PC2D1.FND06.InternalIteration.Descent.{u}
end Expected
end PC2D1.FND06.InternalIteration
