import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_01

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.Core
variable {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

def productEntry (a b z : α) : Form α :=
  bex a (bex (↑₁ b) (pair v1 v0 (↑₂ z)))

def domainEntry (f x : α) : Form α := exist (eval (↑₁ f) (↑₁ x) v0)
def rangeEntry (f y : α) : Form α := exist (eval (↑₁ f) v0 (↑₁ y))

def compositeEntry (f g z : α) : Form α :=
  exist (exist (exist (eval (↑₃ f) v2 v1 ⊓ eval (↑₃ g) v1 v0 ⊓ pair v2 v0 (↑₃ z))))

def restrictedEntry (f a z : α) : Form α :=
  mem z f ⊓ bex a (exist (pair v1 v0 (↑₂ z)))

def mapEntry (a b f : α) : Form α :=
  functionGraph f a ⊓ ball f (productEntry (↑₁ a) (↑₁ b) v0)

def exactSet (p : Form (Option α)) (b : α) : Form α :=
  univ ((mem v0 (↑₁ b)).iff p)

def withValue (p q : Form (Option α)) : Form α := exist (p ⊓ q)

variable {M : Type w} (E : M → M → Prop)
def modelsZF [Nonempty M] := ∀ σ ∈ ZF, satisfies E σ default
def isProduct (a b p : M) := ∀ z, E z p ↔ ∃ x, E x a ∧ ∃ y, E y b ∧ kuratowski E x y z
def isDomain (f d : M) := ∀ x, E x d ↔ ∃ y, graphValue E f x y
def isRange (f r : M) := ∀ y, E y r ↔ ∃ x, graphValue E f x y
def isComposite (f g c : M) := ∀ z, E z c ↔
  ∃ x y t, graphValue E f x y ∧ graphValue E g y t ∧ kuratowski E x t z
def isRestriction (f a r : M) := ∀ z, E z r ↔ E z f ∧ ∃ x, E x a ∧ ∃ y, kuratowski E x y z
def isMaps (a b s : M) := ∀ f, E f s ↔ graphOn E f a ∧
  ∀ z, E z f → ∃ x, E x a ∧ ∃ y, E y b ∧ kuratowski E x y z
def instanceRel [Nonempty M] {n : ℕ} (p : Form (Option (Option (Fin n))))
    (v : Fin n → M) (x y : M) := satisfies E p (fun i => i.elim y (fun j => j.elim x v))
end JointFoundations.FND02.Core

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def graphLogic_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) {α β : Type} (s : α → M)
    (r : β → α) (h : Form β) (p q : Form α) (b : α) (u v : Form (Option α)),
  (satisfies E (Formula.relabel r h) s ↔ satisfies E h (s ∘ r)) ∧
  (satisfies E p.not s ↔ ¬ satisfies E p s) ∧
  (satisfies E (p ⊓ q) s ↔ satisfies E p s ∧ satisfies E q s) ∧
  (satisfies E (p ⊔ q) s ↔ satisfies E p s ∨ satisfies E q s) ∧
  (satisfies E (p.imp q) s ↔ (satisfies E p s → satisfies E q s)) ∧
  (satisfies E (p.iff q) s ↔ (satisfies E p s ↔ satisfies E q s)) ∧
  (satisfies E (univ u) s ↔ ∀ x, satisfies E u (fun i => i.elim x s)) ∧
  (satisfies E (exist u) s ↔ ∃ x, satisfies E u (fun i => i.elim x s)) ∧
  (satisfies E (ball b u) s ↔ ∀ x, E x (s b) → satisfies E u (fun i => i.elim x s)) ∧
  (satisfies E (bex b u) s ↔ ∃ x, E x (s b) ∧ satisfies E u (fun i => i.elim x s)) ∧
  (satisfies E (exactSet u b) s ↔ ∀ x, E x (s b) ↔ satisfies E u (fun i => i.elim x s)) ∧
  (∀ x, satisfies E u (fun i => i.elim x s) →
    (∀ y, satisfies E u (fun i => i.elim y s) → y = x) →
    (satisfies E (withValue u v) s ↔ satisfies E v (fun i => i.elim x s)))

def graphFormulas_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) {α : Type} (s : α → M) (a b z : α),
  (satisfies E (pair a b z) s ↔ kuratowski E (s a) (s b) (s z)) ∧
  (satisfies E (eval a b z) s ↔ graphValue E (s a) (s b) (s z)) ∧
  (satisfies E (functionGraph a b) s ↔ graphOn E (s a) (s b)) ∧
  (satisfies E (productEntry a b z) s ↔ ∃ x, E x (s a) ∧ ∃ y, E y (s b) ∧ kuratowski E x y (s z)) ∧
  (satisfies E (domainEntry a z) s ↔ ∃ y, graphValue E (s a) (s z) y) ∧
  (satisfies E (rangeEntry a z) s ↔ ∃ x, graphValue E (s a) x (s z)) ∧
  (satisfies E (compositeEntry a b z) s ↔
    ∃ x y t, graphValue E (s a) x y ∧ graphValue E (s b) y t ∧ kuratowski E x t (s z)) ∧
  (satisfies E (restrictedEntry a b z) s ↔ E (s z) (s a) ∧ ∃ x, E x (s b) ∧ ∃ y, kuratowski E x y (s z)) ∧
  (satisfies E (mapEntry a b z) s ↔ graphOn E (s z) (s a) ∧
    ∀ w, E w (s z) → ∃ x, E x (s a) ∧ ∃ y, E y (s b) ∧ kuratowski E x y w)

def pairExists_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a b : M), ∃! z, kuratowski E a b z

def pairEquality_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a b c d p q : M),
  kuratowski E a b p → kuratowski E c d q → (p = q ↔ a = c ∧ b = d)

def graphEvaluation_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (f a x : M), graphOn E f a → E x a → ∃! y, graphValue E f x y

def existsProduct_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a b : M), ∃! z, isProduct E a b z

def existsDomain_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a : M), ∃! z, isDomain E a z

def existsRange_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a : M), ∃! z, isRange E a z

def existsComposite_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a b : M), ∃! z, isComposite E a b z

def existsRestriction_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a b : M), ∃! z, isRestriction E a b z

def existsMaps_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a b : M), ∃! z, isMaps E a b z

def mapsPower_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) (a b p s f : M), isProduct E a b p →
  isMaps E a b s → (E f s ↔ graphOn E f a ∧ ∀ z, E z f → E z p)

def exactSubset_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) {n : ℕ} (p : Form (Option (Fin n))) (v : Fin n → M) (a : M),
  ∃! b, ∀ x, E x b ↔ E x a ∧ satisfies E p (fun i => i.elim x v)

def exactImage_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) {n : ℕ} (p : Form (Option (Option (Fin n)))) (v : Fin n → M) (a : M),
  (∀ x, E x a → ∃! y, instanceRel E p v x y) →
  ∃! b, ∀ y, E y b ↔ ∃ x, E x a ∧ instanceRel E p v x y

def exactGraph_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (_ : modelsZF E) {n : ℕ} (p : Form (Option (Option (Fin n)))) (v : Fin n → M) (a : M),
  (∀ x, E x a → ∃! y, instanceRel E p v x y) →
  ∃! f, graphOn E f a ∧ ∀ x y, graphValue E f x y ↔ E x a ∧ instanceRel E p v x y

end Specs.JointFoundations.FND02
