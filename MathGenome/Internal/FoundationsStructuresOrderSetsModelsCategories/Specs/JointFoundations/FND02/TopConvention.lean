import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Posets

universe w
namespace JointFoundations.FND02.Core.Forcing.Top
variable {M : Type w} (E : M → M → Prop)

structure Extension (P R Q S t : M) : Prop where
  fresh : ¬ E t P
  carrier : ∀ x, E x Q ↔ E x P ∨ x = t
  order : ∀ x y, stronger E S x y ↔ stronger E R x y ∨ (E x Q ∧ y = t)
  pre : isPreorder E Q S
  top : greatest E Q S t

def meets (G : Set M) (D : M) := ∃ p ∈ G, E p D

def auto (P R f : M) :=
  graphOn E f P ∧
  (∀ y, E y P ↔ ∃ x, graphValue E f x y) ∧
  (∀ x y z, graphValue E f x z → graphValue E f y z → x = y) ∧
  ∀ x y a b, graphValue E f x a → graphValue E f y b →
    (stronger E R x y ↔ stronger E R a b)

def fixesTop (t f g : M) := ∀ x y, graphValue E g x y ↔
  graphValue E f x y ∨ (x = t ∧ y = t)

def compLaw (f g h : M) := ∀ x y z, graphValue E f x y →
  graphValue E g y z → graphValue E h x z

def identityLaw (f : M) := ∀ x y, graphValue E f x y → x = y

end JointFoundations.FND02.Core.Forcing.Top

open JointFoundations.FND02.Core JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.Forcing.Top
namespace Specs.JointFoundations.FND02.Top

def adjoin_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ P R, isPreorder E P R →
  ∃ Q S t, Extension E P R Q S t ∧ (isPoset E P R → isForcing E Q S t)

def transfer_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ P R Q S t, isPreorder E P R → Extension E P R Q S t →
  dense E Q S P ∧
  (∀ D, dense E P R D → dense E Q S D) ∧
  (∀ F, ∃ B, (∀ D, E D B ↔ E D F ∨ D = P) ∧
    ((∀ D, E D F → dense E P R D) → ∀ D, E D B → dense E Q S D)) ∧
  (∀ G : Set M, filterOn E P R G →
    filterOn E Q S (insert t G) ∧ meets E (insert t G) P ∧
    (∀ x, x ∈ insert t G ↔ ∃ y ∈ G, stronger E S y x) ∧
    (∀ D, meets E G D → meets E (insert t G) D)) ∧
  (∀ K : Set M, filterOn E Q S K → meets E K P →
    filterOn E P R {x | x ∈ K ∧ E x P} ∧
    insert t {x | x ∈ K ∧ E x P} = K ∧
    (∀ D, dense E P R D → meets E K D → meets E {x | x ∈ K ∧ E x P} D)) ∧
  (∀ G, genericOver E P R G → genericOver E Q S (insert t G)) ∧
  (∀ K, genericOver E Q S K → meets E K P ∧ genericOver E P R {x | x ∈ K ∧ E x P}) ∧
  (∀ G, ∃ K, ∀ x, E x K ↔ E x G ∨ x = t) ∧
  (∀ K, ∃ G, ∀ x, E x G ↔ E x K ∧ E x P) ∧
  (ccc E P R ↔ ccc E Q S)

/-- The internal graph L maps every automorphism in any given set to its
extension. The pointwise laws apply to all multiplication tables on that set. -/
def actions_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ P R Q S t, isPreorder E P R → Extension E P R Q S t →
  ∀ A, (∀ f, E f A → auto E P R f) →
  ∃ L B, graphOn E L A ∧ isRange E L B ∧
    (∀ f g, graphValue E L f g → fixesTop E t f g ∧ auto E Q S g ∧
      (identityLaw E f → identityLaw E g)) ∧
    (∀ f g h u v z, graphValue E L f u → graphValue E L g v →
      graphValue E L h z → compLaw E f g h → compLaw E u v z) ∧
    (∀ f g u, graphValue E L f u → graphValue E L g u → f = g)

end Specs.JointFoundations.FND02.Top
