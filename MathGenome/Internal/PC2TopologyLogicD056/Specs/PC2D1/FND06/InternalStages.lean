import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvaluation
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09b1

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.InternalStages
open InternalIteration InternalEvaluation
variable {M : Type u} (E : M → M → Prop)

def Closed (S : Set M) :=
  ∀ a, D01_09b1.Internal.Length E a → ∀ f, graphOn E f a →
    (∀ i y, graphValue E f i y → y ∈ S) → f ∈ S

/-- R is the rank computed in V. Definability permits internal Foundation
even when the ambient membership relation is externally ill-founded. -/
def AgreeBelow (S P : Set M) (r : M) :=
  letI : Nonempty M := ⟨r⟩
  ∀ R, Rank.ranks E R → Reflection.Def₂ E R → ∀ x α, R x α → E α r → (x ∈ S ↔ x ∈ P)

def Elementary (o t i j : M) :=
  let S : Set M := Domain E o t i
  let T : Set M := Domain E o t j
  ∃ (s : S.Nonempty) (w : T.Nonempty) (f : S → T),
    (∀ x y, Map E o t i j x.val y.val ↔ f x = y) ∧
    SetTheory.elementary (stage E S s).r (stage E T w).r f

/-- A set of names covering all predecessor classes of a given name. -/
def SetLike (P : Set M) (p k r g : M) :=
  ∀ f a, Valid E P k r f a → ∃ A,
    (∀ z, E z A → ∃ h b, Valid E P k r h b ∧ kuratowski E h b z ∧ Atom E p k g E h b f a) ∧
    ∀ h b, Valid E P k r h b → Atom E p k g E h b f a →
      ∃ l c z, E z A ∧ kuratowski E l c z ∧ Atom E p k g Eq h b l c

structure Success (o t i j b k r g : M) : Prop where
  small : ∃ l, isOrdSet E l ∧ E k l ∧ (∀ x, E x l → ∃ y, E y l ∧ E x y) ∧
    AgreeBelow E (Domain E o t i) (Domain E o t b) l
  usable : Usable E (Domain E o t i) (Domain E o t b) o k r g
  tests : ∀ p, Coding E p k → Coding E p r →
    Complete E (fun _ => True) o p k r g ∧ SetLike E (Domain E o t b) p k r g
  realizes : Realizes E o t i j b k r g
  presentation : Presentation E o t i j b k r g
  seeds : ∀ I, Domain E o t b I → graphOn E I k → (∀ x, E x k → graphValue E I x x) →
    ∀ a, E a r → QuotientName E o t i I a a
  agreement : AgreeBelow E (Domain E o t i) (Domain E o t j) r

structure Result (o t d : M) : Prop where
  root : ∀ z, Zero E z → ∀ x, Domain E o t z x
  evaluated : ∀ i, Node E o t i → Evaluated E o t i
  table : Table E o t d
  stable : ∀ h, Node E o t h → ∀ s, Same E t s h →
    Stable E o t s h ∧ Evaluated E o s h
  models : ∀ i, Node E o t i → SetTheory.transitiveModel E (Domain E o t i) Core.ZFC
  ordinals : ∀ i, Node E o t i → ∀ a, isOrdSet E a → Domain E o t i a
  closed : ∀ i, Node E o t i → Closed E (Domain E o t i)
  elementary : ∀ i j, Ancestor E o t i j → Elementary E o t i j
  pads : ∀ i j, E i d → Next E i j → Pad E t i →
    ExtendsAt E o t i j i ∧ (∀ x, Domain E o t j x ↔ Domain E o t i x) ∧
    ∀ x y, Map E o t i j x y ↔ Domain E o t i x ∧ x = y
  active : ∀ i j b k r g, E i d → Next E i j → Active E t i b k r g →
    Success E o t i j b k r g

namespace Expected
def stages : Prop :=
  ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
    ∀ o, Omega.leastInductive r o → ∀ t d, Le r d o → Nice r o t d → Result r o t d
end Expected
end PC2D1.FND06.InternalStages
