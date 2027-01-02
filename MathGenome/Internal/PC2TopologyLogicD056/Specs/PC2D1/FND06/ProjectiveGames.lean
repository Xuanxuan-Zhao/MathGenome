import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalTrees
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalPlays

universe u
namespace PC2D1.FND06.ProjectiveGames
open JointFoundations.FND02 JointFoundations.FND02.Core Omega
open InternalTrees InternalPlays.Meaning

variable {M : Type u} (E : M → M → Prop)

structure Space (M : Type u) where
  carrier : M
  near : M → M → M → Prop

def streams (D : M) : Space M := ⟨D, Agree E⟩
def Power (w X D : M) := ∀ x, E x D ↔ finiteSeq E X w x
def Product (D R P : M) :=
  ∀ z, E z P ↔ ∃ x, E x D ∧ ∃ y, E y R ∧ kuratowski E x y z

/-- The maximum product metric, specified by its prefix entourages. -/
def extend (S : Space M) (P : M) : Space M :=
  ⟨P, fun z t n => ∃ x y a b, kuratowski E x y z ∧ kuratowski E a b t ∧
    S.near x a n ∧ Agree E y b n⟩

def Closed (w : M) (S : Space M) (A : M) :=
  incl E A S.carrier ∧ ∀ x, E x S.carrier →
    (∀ n, E n w → ∃ a, E a A ∧ S.near x a n) → E x A

/-- Auxiliary index zero is closed. Positive indices have their usual numbering. -/
def pi (w R : M) : ℕ → Space M → M → Prop
  | 0, S, A => Closed E w S A
  | n+1, S, A => incl E A S.carrier ∧
    ∃ P F, Product E S.carrier R P ∧ pi w R n (extend E S P) F ∧
      ∀ x, E x S.carrier → (E x A ↔ ¬ ∃ y, graphValue E F x y)

def sigma (w R : M) (n : ℕ) (S : Space M) (A : M) :=
  incl E A S.carrier ∧ ∃ B, pi E w R n S B ∧
    ∀ x, E x S.carrier → (E x A ↔ ¬ E x B)

def Zip (x y z : M) :=
  ∀ i a b, graphValue E x i a → graphValue E y i b →
    ∃ c, graphValue E z i c ∧ kuratowski E a b c

def Sync (D R P Z f : M) :=
  finiteSeq E Z P f ∧ oneOne E f ∧ (∀ z, E z Z → ∃ p, graphValue E f p z) ∧
  ∀ x y p z, E x D → E y R → kuratowski E x y p → E z Z →
    (graphValue E f p z ↔ Zip E x y z)

def Correspond (P f A B : M) :=
  ∀ p z, E p P → graphValue E f p z → (E p A ↔ E z B)

/-- Each successor uses the literal product alphabet of the preceding
streams with the integers. At the leaf F is an unrestricted closed parameter. -/
def Tower (w R : M) : ℕ → M → M → M → Prop
  | 0, X, D, A => incl E A D ∧ ∃ F, ClosedOn E w X D F ∧
      ∀ x, E x D → (E x A ↔ ¬ ∃ y, graphValue E F x y)
  | n+1, X, D, A => incl E A D ∧ ∃ Y Z B, Product E X w Y ∧ Power E w Y Z ∧
      Tower w R n Y Z B ∧ ∀ x, E x D → (E x A ↔
        ∀ y, E y R → ∀ z, E z Z → Zip E x y z → ¬ E z B)

def Context [Nonempty M] (w R : M) :=
  SetTheory.models E Core.ZFC ∧ leastInductive E w ∧ Power E w w R

namespace Expected
variable [Nonempty M]
def projection : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (w R : M),
  Context E w R → ∀ n S A, sigma E w R (n+1) S A ↔ incl E A S.carrier ∧
    ∃ P F, Product E S.carrier R P ∧ pi E w R n (extend E S P) F ∧
      ∀ x, E x S.carrier → (E x A ↔ ∃ y, graphValue E F x y)

def synchronous : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (w R : M),
  Context E w R → ∀ X D Y Z P, Power E w X D → Product E X w Y → Power E w Y Z →
    Product E D R P → ∃ f, Sync E D R P Z f ∧
      (∀ x y p z a b q t n, kuratowski E x y p → kuratowski E a b q →
        graphValue E f p z → graphValue E f q t → E n w →
        (Agree E z t n ↔ Agree E x a n ∧ Agree E y b n)) ∧
      ∀ n A B, incl E A P → incl E B Z → Correspond E P f A B →
        (pi E w R n (extend E (streams E D) P) A ↔ pi E w R n (streams E Z) B) ∧
        (sigma E w R (n+1) (extend E (streams E D) P) A ↔ sigma E w R (n+1) (streams E Z) B)

def countable : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (w R : M),
  Context E w R → ∀ X Y, Product E X w Y → (∃ f, embedding E w X f) → ∃ g, embedding E w Y g

def layers : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (w R : M),
  Context E w R → ∀ n X D A, Power E w X D →
    (pi E w R (n+1) (streams E D) A ↔ Tower E w R n X D A)

def lowest : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (w R : M),
  Context E w R → ∀ X D A, Power E w X D →
    sigma E w R 1 (streams E D) A ∨ pi E w R 1 (streams E D) A →
    sigma E w R 2 (streams E D) A ∧ pi E w R 2 (streams E D) A

def dummy : Prop := ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (w R : M),
  Context E w R → ∀ n t A d, fullTree E w w t → E d w → sigma E w R (n+1) (streams E R) A →
    ∃ h B D, dummyTree E w w t d h ∧ dualPay E w w t A d B ∧ game E w w h B ∧
      (∀ y, E y D ↔ branch E w w h y) ∧ pi E w R (n+1) (streams E D) B ∧
      (determined E w w t A ↔ determined E w w h B)
end Expected
end PC2D1.FND06.ProjectiveGames
