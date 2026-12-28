import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Omega

universe w
namespace JointFoundations.FND02.Core.Forcing
open Omega

/- P is the carrier and R the order graph. The ambient membership
structure for internal predicates is the ground itself. Properties of
subsets and sequences are stated separately from the order axioms. -/
variable {M : Type w} (E : M → M → Prop)

def stronger (R q p : M) : Prop := graphValue E R q p

def isPreorder (P R : M) : Prop :=
  (∃ p, E p P) ∧
  (∀ z, E z R → ∃ q, E q P ∧ ∃ p, E p P ∧ kuratowski E q p z) ∧
  (∀ p, E p P → stronger E R p p) ∧
  ∀ r q p, E r P → E q P → E p P →
    stronger E R r q → stronger E R q p → stronger E R r p

def isPoset (P R : M) : Prop :=
  isPreorder E P R ∧ ∀ p q, E p P → E q P →
    stronger E R p q → stronger E R q p → p = q

def greatest (P R one : M) : Prop :=
  E one P ∧ ∀ p, E p P → stronger E R p one

def isForcing (P R one : M) : Prop :=
  isPoset E P R ∧ greatest E P R one

def compatible (P R p q : M) : Prop :=
  ∃ r, E r P ∧ stronger E R r p ∧ stronger E R r q

def incompatible (P R p q : M) : Prop := ¬ compatible E P R p q

def antichain (P R A : M) : Prop :=
  incl E A P ∧ ∀ p q, E p A → E q A → p ≠ q → incompatible E P R p q

def atMostCountable (A : M) : Prop :=
  ∃ o, leastInductive E o ∧ ∃ f, graphOn E f A ∧
    (∀ x n, graphValue E f x n → E n o) ∧
    ∀ x y n, graphValue E f x n → graphValue E f y n → x = y

def ccc (P R : M) : Prop :=
  ∀ A, antichain E P R A → atMostCountable E A

def denseBelow (P R D p : M) : Prop :=
  incl E D P ∧ E p P ∧ ∀ q, E q P → stronger E R q p →
    ∃ r, E r D ∧ stronger E R r q

def dense (P R D : M) : Prop :=
  incl E D P ∧ ∀ q, E q P → ∃ r, E r D ∧ stronger E R r q

def predenseBelow (P R D p : M) : Prop :=
  incl E D P ∧ E p P ∧ ∀ q, E q P → stronger E R q p →
    ∃ r, E r D ∧ compatible E P R q r

def predense (P R D : M) : Prop :=
  incl E D P ∧ ∀ q, E q P → ∃ r, E r D ∧ compatible E P R q r

def isOpen (P R D : M) : Prop :=
  incl E D P ∧ ∀ p q, E p D → E q P → stronger E R q p → E q D

def filterOn (P R : M) (G : Set M) : Prop :=
  (∀ p ∈ G, E p P) ∧ G.Nonempty ∧
  (∀ p ∈ G, ∀ q, E q P → stronger E R p q → q ∈ G) ∧
  ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, stronger E R r p ∧ stronger E R r q

def isFilter (P R G : M) : Prop :=
  filterOn E P R {p | E p G}

/-- E interprets the ground. G may be an external subset. -/
def genericOver (P R : M) (G : Set M) : Prop :=
  filterOn E P R G ∧ ∀ D, dense E P R D → ∃ p ∈ G, E p D

/-- Ambient version for a transitive ground W containing P and R.
Only dense sets belonging to W are tested. -/
def isGeneric (W P R G : M) : Prop :=
  isFilter E P R G ∧ ∀ D, E D W → dense E P R D → ∃ p, E p G ∧ E p D

def descending (P R o f : M) : Prop :=
  graphOn E f o ∧ (∀ i p, graphValue E f i p → E p P) ∧
  ∀ i j p q, E i j → graphValue E f i p → graphValue E f j q → stronger E R q p

def lowerBound (P R f r : M) : Prop :=
  E r P ∧ ∀ i p, graphValue E f i p → stronger E R r p

def countablyClosed (P R : M) : Prop :=
  ∃ o, leastInductive E o ∧ ∀ f, descending E P R o f → ∃ r, lowerBound E P R f r

end JointFoundations.FND02.Core.Forcing

open JointFoundations.FND02.Core.Forcing
namespace Specs.JointFoundations.FND02.Forcing

def stronger_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def stronger_value : stronger_type.{w} := @stronger

def isPreorder_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def isPreorder_value : isPreorder_type.{w} := @isPreorder

def isPoset_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def isPoset_value : isPoset_type.{w} := @isPoset

def greatest_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def greatest_value : greatest_type.{w} := @greatest

def isForcing_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def isForcing_value : isForcing_type.{w} := @isForcing

def compatible_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → Prop
def compatible_value : compatible_type.{w} := @compatible

def incompatible_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → Prop
def incompatible_value : incompatible_type.{w} := @incompatible

def antichain_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def antichain_value : antichain_type.{w} := @antichain

def atMostCountable_type := ∀ {M : Type w}, (M → M → Prop) → M → Prop
def atMostCountable_value : atMostCountable_type.{w} := @atMostCountable

def ccc_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def ccc_value : ccc_type.{w} := @ccc

def denseBelow_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → Prop
def denseBelow_value : denseBelow_type.{w} := @denseBelow

def dense_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def dense_value : dense_type.{w} := @dense

def predenseBelow_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → Prop
def predenseBelow_value : predenseBelow_type.{w} := @predenseBelow

def predense_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def predense_value : predense_type.{w} := @predense

def isOpen_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def isOpen_value : isOpen_type.{w} := @isOpen

def filterOn_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Set M → Prop
def filterOn_value : filterOn_type.{w} := @filterOn

def isFilter_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def isFilter_value : isFilter_type.{w} := @isFilter

def genericOver_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Set M → Prop
def genericOver_value : genericOver_type.{w} := @genericOver

def isGeneric_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → Prop
def isGeneric_value : isGeneric_type.{w} := @isGeneric

def descending_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → Prop
def descending_value : descending_type.{w} := @descending

def lowerBound_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → Prop
def lowerBound_value : lowerBound_type.{w} := @lowerBound

def countablyClosed_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def countablyClosed_value : countablyClosed_type.{w} := @countablyClosed

end Specs.JointFoundations.FND02.Forcing
