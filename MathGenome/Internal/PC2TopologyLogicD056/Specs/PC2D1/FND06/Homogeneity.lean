import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BranchLimit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Measures

/-! FND06-D01-09d1. Work in the current membership universe. Words, trees,
families and countable sequences are sets there. Classes are given in
collapsed coordinates, with ambient membership and set-coded restrictions. -/
namespace PC2D1.FND06.Homogeneity
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
universe u
variable {A : Type u} (E : A → A → Prop)

def word (ω X s : A) : Prop := ∃ n, E n ω ∧ finiteSeq E X n s

def cut (x n s : A) : Prop := graphOn E s n ∧ setIncl E s x

def node (T n s t : A) : Prop :=
  ∃ p, E p T ∧ graphOn E p n ∧ ∀ i, E i n →
    ∃ a b c, graphValue E s i a ∧ graphValue E t i b ∧
      graphValue E p i c ∧ kuratowski E a b c

def tree (ω X γ T : A) : Prop :=
  (∀ p, E p T → ∃ n, E n ω ∧ graphOn E p n ∧
    ∀ i c, graphValue E p i c → ∃ a b, E a X ∧ E b γ ∧ kuratowski E a b c) ∧
  ∀ p, E p T → ∀ n, graphOn E p n → ∀ m, E m n → ∀ q, cut E p m q → E q T

/-- U is the entire synchronized section at s of length n. -/
def sectionAt (γ T n s U : A) : Prop :=
  ∀ t, E t U ↔ finiteSeq E γ n t ∧ node E T n s t

def projects (ω X γ T x : A) : Prop :=
  finiteSeq E X ω x ∧ ∃ z, finiteSeq E γ ω z ∧
    ∀ n, E n ω → ∃ s t, cut E x n s ∧ cut E z n t ∧ node E T n s t

/-- Pushforward of V at length m to U at length n. -/
def pushes (γ n m U V : A) : Prop :=
  ∀ B, (∀ t, E t B → finiteSeq E γ n t) →
    (E B U ↔ ∃ C, E C V ∧ ∀ v, E v C ↔
      finiteSeq E γ m v ∧ ∃ t, cut E v n t ∧ E t B)

def simultaneous (ω γ μ x : A) : Prop :=
  ∀ Z, graphOn E Z ω →
    (∀ n, E n ω → ∃ s U B, cut E x n s ∧ graphValue E μ s U ∧
      graphValue E Z n B ∧ E B U) →
    ∃ z, finiteSeq E γ ω z ∧ ∀ n, E n ω →
      ∃ B t, graphValue E Z n B ∧ cut E z n t ∧ E t B

variable [Nonempty A]

def parameters (ω X γ T η : A) : Prop :=
  SetTheory.models E ZFC ∧ leastInductive E ω ∧ (∃ a, E a X) ∧
  (sizeBelow E X ω ∨ measureCardinality E X ω) ∧ isOrdSet E γ ∧
  tree E ω X γ T ∧ uncountableInitialOrdinal E η

def filterData (ω X γ T η μ : A) : Prop :=
  (∃ D, (∀ s, E s D ↔ word E ω X s) ∧ graphOn E μ D) ∧
  ∀ n, E n ω → ∀ s, finiteSeq E X n s → ∀ U, graphValue E μ s U →
    (∃ P, (∀ t, E t P ↔ finiteSeq E γ n t) ∧
      powerUltrafilter E P U ∧ kappaComplete E η P U) ∧
    (∃ B, sectionAt E γ T n s B ∧ E B U) ∧
    ∀ k, E k n → ∀ r, cut E s k r → ∀ V, graphValue E μ r V → pushes E γ k n V U

def filterSystem (ω X γ T η μ : A) : Prop :=
  parameters E ω X γ T η ∧ filterData E ω X γ T η μ ∧
    ∀ x, projects E ω X γ T x → simultaneous E ω γ μ x

def homogeneous (ω X γ T η : A) : Prop := ∃ μ, filterSystem E ω X γ T η μ

/-- j is used only on the indicated domains. The table on b includes
all stages at once, including identities coding stage membership on b. -/
def restrictions (ω X : A) (M : A → Set A) (j : A → A → A → A) : Prop :=
  ∀ b, ∃ G, ∀ p, E p G ↔ ∃ s t a st key,
    word E ω X s ∧ word E ω X t ∧ setIncl E s t ∧ E a b ∧ a ∈ M s ∧
    kuratowski E s t st ∧ kuratowski E st a key ∧ kuratowski E key (j s t a) p

def embedding (S R : Set A) (j : A → A) : Prop :=
  ∃ h : ∀ a, a ∈ S → j a ∈ R,
    ∀ {n} (p : JointFoundations.FND02.TupleForm n) (v : Fin n → S),
      inside E S p v ↔ inside E R p (fun i => ⟨j (v i), h _ (v i).property⟩)

/-- Membership on branch tags, tested at a common later prefix as in 09a3. -/
def later (ω x : A) (M : A → Set A) (j : A → A → A → A) (p q : A) : Prop :=
  ∃ s t r a b, kuratowski E s a p ∧ kuratowski E t b q ∧
    a ∈ M s ∧ b ∈ M t ∧
    (∃ i, E i ω ∧ cut E x i s) ∧ (∃ k, E k ω ∧ cut E x k t) ∧
    (∃ l, E l ω ∧ cut E x l r) ∧ setIncl E s r ∧ setIncl E t r ∧
    E (j s r a) (j t r b)

/-- No descending sequence of representatives in V. No requirement
that the sequence or its union belong to any image model. -/
def limitWF (ω x : A) (M : A → Set A) (j : A → A → A → A) : Prop :=
  ¬ ∃ d, graphOn E d ω ∧ ∀ i, E i ω → ∃ k p q, nextSet E i k ∧
    graphValue E d k p ∧ graphValue E d i q ∧ later E ω x M j p q

/-- Transitive stages are well founded in V by Foundation. This uses
no external well-foundedness hypothesis on the ambient ZFC interpretation. -/
def modelData (ω X γ T η : A) (M : A → Set A) (j : A → A → A → A) (f : A) : Prop :=
  restrictions E ω X M j ∧
  (∃ D, (∀ s, E s D ↔ word E ω X s) ∧ graphOn E f D) ∧
  ∃ e, voidSet E e ∧ M e = Set.univ ∧
    ∀ n, E n ω → ∀ s, finiteSeq E X n s →
      SetTheory.transitiveModel E (M s) ZFC ∧
      (∀ a ∈ M s, j s s a = a) ∧
      ∃ a B, graphValue E f s a ∧ a ∈ M s ∧ sectionAt E γ T n s B ∧ E a (j e s B) ∧
        ∀ t, word E ω X t → setIncl E s t →
          embedding E (M s) (M t) (j s t) ∧
          (∀ α, E α η → α ∈ M s ∧ j s t α = α) ∧
          (∀ b, graphValue E f t b → cut E b n (j s t a)) ∧
          ∀ r, word E ω X r → setIncl E t r → ∀ y ∈ M s, j t r (j s t y) = j s r y

def modelSystem (ω X γ T η : A) (M : A → Set A) (j : A → A → A → A) (f : A) : Prop :=
  parameters E ω X γ T η ∧ modelData E ω X γ T η M j f ∧
    ∀ x, projects E ω X γ T x → limitWF E ω x M j

def modelHomogeneous (ω X γ T η : A) : Prop :=
  ∃ M j f, modelSystem E ω X γ T η M j f

namespace Expected
def wordType := {A : Type u} → (A → A → Prop) →
  A → A → A → Prop
def cutType := {A : Type u} → (A → A → Prop) →
  A → A → A → Prop
def nodeType := {A : Type u} → (A → A → Prop) →
  A → A → A → A → Prop
def treeType := {A : Type u} → (A → A → Prop) →
  A → A → A → A → Prop
def sectionAtType := {A : Type u} → (A → A → Prop) →
  A → A → A → A → A → Prop
def projectsType := {A : Type u} → (A → A → Prop) →
  A → A → A → A → A → Prop
def pushesType := {A : Type u} → (A → A → Prop) →
  A → A → A → A → A → Prop
def simultaneousType := {A : Type u} → (A → A → Prop) →
  A → A → A → A → Prop
def parametersType := {A : Type u} → (A → A → Prop) → [Nonempty A] →
  A → A → A → A → A → Prop
def filterDataType := {A : Type u} → (A → A → Prop) → [Nonempty A] →
  A → A → A → A → A → A → Prop
def filterSystemType := {A : Type u} → (A → A → Prop) → [Nonempty A] →
  A → A → A → A → A → A → Prop
def homogeneousType := {A : Type u} → (A → A → Prop) → [Nonempty A] →
  A → A → A → A → A → Prop
def restrictionsType := {A : Type u} → (A → A → Prop) →
  A → A → (A → Set A) → (A → A → A → A) → Prop
def embeddingType := {A : Type u} → (A → A → Prop) →
  Set A → Set A → (A → A) → Prop
def laterType := {A : Type u} → (A → A → Prop) →
  A → A → (A → Set A) → (A → A → A → A) → A → A → Prop
def limitWFType := {A : Type u} → (A → A → Prop) →
  A → A → (A → Set A) → (A → A → A → A) → Prop
def modelDataType := {A : Type u} → (A → A → Prop) →
  A → A → A → A → A → (A → Set A) → (A → A → A → A) → A → Prop
def modelSystemType := {A : Type u} → (A → A → Prop) → [Nonempty A] →
  A → A → A → A → A → (A → Set A) → (A → A → A → A) → A → Prop
def modelHomogeneousType := {A : Type u} → (A → A → Prop) → [Nonempty A] →
  A → A → A → A → A → Prop
end Expected
end PC2D1.FND06.Homogeneity
