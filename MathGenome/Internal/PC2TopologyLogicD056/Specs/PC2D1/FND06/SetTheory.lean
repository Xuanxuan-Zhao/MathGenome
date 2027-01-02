import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ChoicePrinciples
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClassReflection

open JointFoundations.FND02
open FirstOrder.Language
universe u v
namespace PC2D1.FND06.SetTheory

/- L, Form, TupleForm, ClassCode and Core.{interpret,satisfies,ZF,ZFC,
dependentChoiceAx,innerModel,definableInnerModel} are the FND02 objects.
Class truth is indexed by standard formulas, even over nonstandard carriers. -/

def models {M : Type u} [Nonempty M] (E : M → M → Prop) (T : L.Theory) : Prop :=
  ∀ σ ∈ T, Core.satisfies E σ default

def ZFDC : L.Theory := insert Core.dependentChoiceAx Core.ZF

/-- Syntactic Σ₁ in existential normal form, including an empty prefix.
There is no appeal to equivalence over a stronger set theory. -/
inductive SigmaOne : {α : Type} → Form α → Prop
  | bounded {α : Type} {p : Form α} : DeltaZero p → SigmaOne p
  | witness {α : Type} {p : Form (Option α)} : SigmaOne p → SigmaOne (Core.exist p)

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)

/-- Choice directly on a set of nonempty sets. -/
def setChoice : L.Sentence :=
  Core.univ ((Core.ball v0 (Core.empty v0).not).imp
    (Core.exist (Core.functionGraph v0 v1 ⊓
      Core.ball v1 (Core.bex v0 (Core.eval v2 v1 v0)))))

/-- C06-04a and C06-06. Build from the retained axioms so neither
Power Set nor unrestricted Replacement is inherited. -/
def weakTheory : L.Theory :=
  {Core.extensionalityAx, Core.emptySetAx, Core.pairingAx, Core.unionAx,
    Core.infinityAx, Core.foundationAx, setChoice} ∪
  {σ | ∃ n : ℕ, ∃ p : Form (Option (Fin n)), σ = Core.separation p} ∪
  {σ | ∃ n : ℕ, ∃ p : BinaryForm (Fin n), SigmaOne p ∧ σ = Core.replacement p}

/-- For rank segments one can require individual instances at the
specified domain and parameters. Slot none is the output. -/
def collectsAt {M : Type u} [Nonempty M] (E : M → M → Prop) {n : ℕ}
    (p : BinaryForm (Fin n)) (s : Fin n → M) (a : M) : Prop :=
  let R := fun x y => Core.satisfies E p (fun i => i.elim y (fun j => j.elim x s))
  (∀ x, E x a → ∃ y, R x y) → ∃ b, ∀ x, E x a → ∃ y, E y b ∧ R x y

def choosesAt {M : Type u} [Nonempty M] (E : M → M → Prop) {n : ℕ}
    (p : BinaryForm (Fin n)) (s : Fin n → M) (a : M) : Prop :=
  let R := fun x y => Core.satisfies E p (fun i => i.elim y (fun j => j.elim x s))
  (∀ x, E x a → ∃ y, R x y) →
    ∃ f, Core.graphOn E f a ∧ ∀ x, E x a → ∃ y, Core.graphValue E f x y ∧ R x y

/-- Disjoint slots for the original free variables and the class parameters. -/
def relative {M : Type u} (c : ClassCode M) {α : Type} (p : Form α) :
    Form (α ⊕ Fin c.arity) :=
  Core.translate (Formula.relabel (Option.map Sum.inr) c.predicate) Sum.inl p

def elementary {M : Type u} {N : Type v} [Nonempty M] [Nonempty N]
    (E : M → M → Prop) (F : N → N → Prop) (j : M → N) : Prop :=
  ∀ {n : ℕ} (p : TupleForm n) (s : Fin n → M),
    Core.satisfies E p s ↔ Core.satisfies F p (j ∘ s)

/-- Ambient sets coding a nonempty domain and a binary relation. -/
structure SetStructure {M : Type u} (E : M → M → Prop) where
  domain : M
  edges : M
  valid : Core.Truth.StructureOK E false domain edges domain

/-- For internal syntax and assignment codes use Core.Truth.TrueAt E P false
d r d c s with the FND02 syntax programs. Here p is standard syntax. -/
def codedTruth {M : Type u} {E : M → M → Prop} (A : SetStructure E)
    {α : Type} (p : Form α) (s : α → {x // E x A.domain}) : Prop :=
  Core.truth (fun x y => Core.graphValue E A.edges x.val y.val) p s

/-- External evaluation on a nonempty transitive subdomain with inherited membership. -/
def transitiveModel {M : Type u} (E : M → M → Prop) (S : Set M) (T : L.Theory) : Prop :=
  S.Nonempty ∧ Core.transitiveClass E S ∧ ∀ σ ∈ T, Core.inside E S σ default

end PC2D1.FND06.SetTheory

namespace PC2D1.FND06.SetTheory.Expected
def theory := L.Theory
def sentence := L.Sentence
def model := ∀ {M : Type u} [Nonempty M], (M → M → Prop) → L.Theory → Prop
def sigmaValue := @SigmaOne
def structureValue := @SetStructure
def complexity := ∀ {α : Type}, Form α → Prop
def instanceAt := ∀ {M : Type u} [Nonempty M], (M → M → Prop) →
  ∀ {n : ℕ}, BinaryForm (Fin n) → (Fin n → M) → M → Prop
def translation := ∀ {M : Type u} (c : ClassCode M) {α : Type},
  Form α → Form (α ⊕ Fin c.arity)
def mapType := ∀ {M : Type u} {N : Type v} [Nonempty M] [Nonempty N],
  (M → M → Prop) → (N → N → Prop) → (M → N) → Prop
def structureType := ∀ {M : Type u}, (M → M → Prop) → Type u
def evaluation := ∀ {M : Type u} {E : M → M → Prop} (A : SetStructure E) {α : Type},
  Form α → (α → {x // E x A.domain}) → Prop
def transitive := ∀ {M : Type u}, (M → M → Prop) → Set M → L.Theory → Prop
def inner := ∀ {M : Type u}, (M → M → Prop) → L.Theory → Set M → Prop
def definedInner := ∀ {M : Type u}, (M → M → Prop) → [Nonempty M] → L.Theory → ClassCode M → Prop
def realization := ∀ {M : Type u} [Nonempty M], (M → M → Prop) →
  ∀ {α : Type}, Form α → (α → M) → Prop

/- Keep the comparison values in this independent module while sharing
the canonical FND02 definitions with all consumers. -/
def ZFValue := @JointFoundations.FND02.Core.ZF
def ZFCValue := @JointFoundations.FND02.Core.ZFC
def dependentChoiceAxValue := @JointFoundations.FND02.Core.dependentChoiceAx
def innerModelValue := @JointFoundations.FND02.Core.innerModel
def definableInnerModelValue := @JointFoundations.FND02.Core.definableInnerModel
def satisfiesValue := @JointFoundations.FND02.Core.satisfies
end PC2D1.FND06.SetTheory.Expected
