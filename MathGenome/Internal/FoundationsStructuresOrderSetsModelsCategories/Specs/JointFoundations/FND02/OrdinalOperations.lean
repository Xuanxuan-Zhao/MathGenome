import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C02_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C02_02

universe w
namespace JointFoundations.FND02.Core.Arithmetic
open Omega OrdinalRec ClassRec
variable {M : Type w} (E : M → M → Prop)

def atLeastTwo (a : M) := ∃ i j, E i j ∧ E j a

def one (u : M) := ∃ z, voidSet E z ∧ nextSet E z u

def continuous (f : M → M) := ∀ b, isOrdSet E b → limitAt E b →
  ∀ x, E x (f b) ↔ ∃ i, E i b ∧ E x (f i)

def increasing (f : M → M) := ∀ b, isOrdSet E b → ∀ i, E i b → E (f i) (f b)

/-- The two components of the concatenation map are the identity and i ↦ a+i.
The second is strictly increasing by the separate increasing clause. -/
def concatenation (add : M → M → M) (a b : M) :=
  (∀ x, E x (add a b) ↔ E x a ∨ ∃ i, E i b ∧ x = add a i) ∧
  ∀ x, E x a → ∀ i, E i b → E x (add a i)

/-- The lexicographic product is enumerated by (i,j) ↦ a*i+j. -/
def copies (add mul : M → M → M) (a b : M) :=
  (∀ x, E x (mul a b) ↔ ∃ i, E i b ∧ ∃ j, E j a ∧ x = add (mul a i) j) ∧
  ∀ i, E i b → ∀ j, E j a → ∀ k, E k b → ∀ l, E l a →
    (E (add (mul a i) j) (add (mul a k) l) ↔ E i k ∨ i = k ∧ E j l)

def coded [Nonempty M] (q : Rel 1) (f : M → M → M) (a : M) :=
  ∀ b, isOrdSet E b → isOrdSet E (f a b) ∧
    ∀ y, instanceRel E q (fun _ => a) b y ↔ y = f a b

def laws [Nonempty M] (A B C : Rel 1) (add mul pow : M → M → M) :=
  (∀ a, isOrdSet E a →
    coded E A add a ∧ coded E B mul a ∧
    increasing E (add a) ∧ continuous E (add a) ∧
    (¬ voidSet E a → increasing E (mul a)) ∧ continuous E (mul a) ∧
    (∀ b, isOrdSet E b →
      concatenation E add a b ∧ copies E add mul a b ∧
      (voidSet E b → add a b = a ∧ voidSet E (mul a b)) ∧
      (∀ s, nextSet E b s → nextSet E (add a b) (add a s) ∧ mul a s = add (mul a b) a) ∧
      ∀ c, isOrdSet E c →
        (setIncl E a b → setIncl E (add a c) (add b c)) ∧
        add (add a b) c = add a (add b c)) ∧
    (atLeastTwo E a → coded E C pow a ∧ increasing E (pow a) ∧ continuous E (pow a) ∧
      ∀ b, isOrdSet E b → ¬ voidSet E (pow a b) ∧
        (voidSet E b → one E (pow a b)) ∧
        ∀ s, nextSet E b s → pow a s = mul (pow a b) a)) ∧
  ∀ o, leastInductive E o → isOrdSet E o ∧ atLeastTwo E o ∧
    ∀ b, isOrdSet E b → setIncl E b (pow o b)

end JointFoundations.FND02.Core.Arithmetic

open JointFoundations.FND02.Core JointFoundations.FND02.Core.ClassRec
namespace Specs.JointFoundations.FND02
def ordinalOperations_type : Prop :=
  ∃ A B C : Rel 1, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∃ add mul pow, Arithmetic.laws E A B C add mul pow
end Specs.JointFoundations.FND02
