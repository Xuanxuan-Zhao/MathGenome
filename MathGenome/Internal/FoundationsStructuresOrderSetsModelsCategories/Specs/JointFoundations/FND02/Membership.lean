import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Syntax

open FirstOrder FirstOrder.Language
universe w

namespace JointFoundations.FND02

abbrev L : Language.{0,0} where
  Functions _ := Empty
  Relations n := PLift (n = 2)

abbrev Form (α : Type) := L.Formula α
abbrev Named := Form ℕ
abbrev TupleForm (n : ℕ) := Form (Fin n)

def symbol : L.Relations 2 := ⟨rfl⟩

/-- A unary class presentation with a finite tuple of set parameters.
The distinguished variable is none. -/
structure ClassCode (M : Type w) where
  arity : ℕ
  predicate : Form (Option (Fin arity))
  params : Fin arity → M

namespace Core

abbrev interpret {M : Type w} (E : M → M → Prop) : L.Structure M where
  funMap f := nomatch f
  RelMap {_n} r xs := E (xs (Fin.cast r.down.symm 0)) (xs (Fin.cast r.down.symm 1))

def satisfies {M : Type w} [Nonempty M] (E : M → M → Prop) {α : Type}
    (p : Form α) (s : α → M) : Prop :=
  letI := interpret E
  Formula.Realize p s

def classSet {M : Type w} [Nonempty M] (E : M → M → Prop) (c : ClassCode M) : Set M :=
  {x | satisfies E c.predicate (fun i => i.elim x c.params)}

def entails (T : L.Theory) {α : Type} (p : Form α) : Prop :=
  FND03.Consequence T p

variable {α : Type}

def mem (x y : α) : Form α := Relations.formula₂ symbol (.var x) (.var y)

def eq (x y : α) : Form α := Term.equal (.var x) (.var y)

/-- The new slot is level zero. Existing bound levels shift up by one. -/
def bind (p : Form (Option α)) : L.BoundedFormula α 1 :=
  BoundedFormula.relabel (n := 1) (fun i => i.elim (.inr 0) Sum.inl) p

def univ (p : Form (Option α)) : Form α := (bind p).all
def exist (p : Form (Option α)) : Form α := (bind p).ex

def ball (y : α) (p : Form (Option α)) : Form α :=
  univ ((mem none (some y)).imp p)

def bex (y : α) (p : Form (Option α)) : Form α :=
  exist (mem none (some y) ⊓ p)

def subset (x y : α) : Form α := ball x (mem none (some y))
def empty (x : α) : Form α := univ (mem none (some x)).not

def successor (x y : α) : Form α :=
  univ ((mem none (some y)).iff (mem none (some x) ⊔ eq none (some x)))

def unordered (x y z : α) : Form α :=
  univ ((mem none (some z)).iff (eq none (some x) ⊔ eq none (some y)))

local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

/-- z = {{x}, {x,y}} -/
def pair (x y z : α) : Form α :=
  exist (unordered (↑₁ x) (↑₁ x) none ⊓
    exist (unordered (↑₂ x) (↑₂ y) none ⊓ unordered (some none) none (↑₂ z)))

def eval (f x y : α) : Form α := bex f (pair (↑₁ x) (↑₁ y) none)

def relation (r : α) : Form α :=
  ball r (exist (exist (pair (some none) none (↑₂ none))))

def domain (f d : α) : Form α :=
  univ ((mem none (↑₁ d)).iff (exist (eval (↑₂ f) (some none) none)))

def uniqueValue (f x : α) : Form α :=
  exist (eval (↑₁ f) (↑₁ x) none ⊓
    univ ((eval (↑₂ f) (↑₂ x) none).imp (eq none (some none))))

/-- Every entry is an ordered pair from d, with exactly one value per input. -/
def functionGraph (f d : α) : Form α :=
  domain f d ⊓ ball d (uniqueValue (↑₁ f) none) ⊓
    ball f (bex (↑₁ d) (exist (pair (some none) none (↑₂ none))))

/-- g consists exactly of the entries of f whose first coordinate belongs to a. -/
def restriction (f a g : α) : Form α :=
  univ ((mem none (↑₁ g)).iff (mem none (↑₁ f) ⊓
    bex (↑₁ a) (exist (pair (some none) none (↑₂ none)))))

def numeral : ∀ {β : Type}, ℕ → β → Form β
  | _, 0, x => empty x
  | _, n+1, x => exist (numeral n none ⊓ successor none (some x))

/-- A tuple is a graph on the von Neumann ordinal n, including the empty graph for n=0. -/
noncomputable def tuple {n : ℕ} (xs : Fin n → α) (f : α) : Form α :=
  exist (numeral n none ⊓ functionGraph (some f) none ⊓
    BoundedFormula.iInf (fun i : Fin n =>
      bex none (numeral i.val none ⊓ eval (↑₂ f) none (↑₂ (xs i)))))

/-- Guard parameters occupy free slots. The guard's own binders start
above all levels in scope, including the newly quantified variable. -/
def guarded (D : Form (Option α)) : ∀ {n}, L.BoundedFormula α n → L.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t u => .equal t u
  | _, .rel r ts => .rel r ts
  | _, .imp p q => .imp (guarded D p) (guarded D q)
  | n, .all p => .all ((BoundedFormula.relabel (n := n+1)
      (fun i => i.elim (.inr (Fin.last n)) Sum.inl) D).imp (guarded D p))

def relativize (D : Form (Option α)) (p : Form α) : Form α := guarded D p

end Core
end JointFoundations.FND02

open JointFoundations.FND02
namespace Specs.JointFoundations.FND02

def language_type := Language.{0,0}
def interpret_type := ∀ {M : Type w}, (M → M → Prop) → L.Structure M
def satisfies_type := ∀ {M : Type w} [Nonempty M], (M → M → Prop) → ∀ {α : Type}, Form α → (α → M) → Prop
def classSet_type := ∀ {M : Type w} [Nonempty M], (M → M → Prop) → ClassCode M → Set M
def entails_type := L.Theory → ∀ {α : Type}, Form α → Prop
def empty_type := ∀ {α : Type}, α → Form α
def relation_type := ∀ {α : Type}, α → Form α
def mem_type := ∀ {α : Type}, α → α → Form α
def eq_type := ∀ {α : Type}, α → α → Form α
def subset_type := ∀ {α : Type}, α → α → Form α
def successor_type := ∀ {α : Type}, α → α → Form α
def domain_type := ∀ {α : Type}, α → α → Form α
def uniqueValue_type := ∀ {α : Type}, α → α → Form α
def functionGraph_type := ∀ {α : Type}, α → α → Form α
def unordered_type := ∀ {α : Type}, α → α → α → Form α
def pair_type := ∀ {α : Type}, α → α → α → Form α
def eval_type := ∀ {α : Type}, α → α → α → Form α
def restriction_type := ∀ {α : Type}, α → α → α → Form α
def bind_type := ∀ {α : Type}, Form (Option α) → L.BoundedFormula α 1
def numeral_type := ∀ {β : Type}, ℕ → β → Form β
def tuple_type := ∀ {α : Type} {n : ℕ}, (Fin n → α) → α → Form α
def guarded_type := ∀ {α : Type}, Form (Option α) → ∀ {n}, L.BoundedFormula α n → L.BoundedFormula α n
def relativize_type := ∀ {α : Type}, Form (Option α) → Form α → Form α
def univ_type := ∀ {α : Type}, Form (Option α) → Form α
def exist_type := ∀ {α : Type}, Form (Option α) → Form α
def ball_type := ∀ {α : Type}, α → Form (Option α) → Form α
def bex_type := ∀ {α : Type}, α → Form (Option α) → Form α

def memClause_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (x y : α), Core.satisfies E (Core.mem x y) s ↔ E (s x) (s y)

def guardSlot_type : Prop := ∀ {M : Type w} [L.Structure M] {α : Type}
    (s : α → M) (D : Form (Option α)) {n : ℕ} (xs : Fin n → M) (a : M),
    (BoundedFormula.relabel (n := n+1)
      (fun i => i.elim (.inr (Fin.last n)) Sum.inl) D).Realize s (Fin.snoc xs a) ↔
      Formula.Realize D (fun i => i.elim a s)

def univClause_type : Prop := ∀ {M : Type w} [L.Structure M] {α : Type}
    (s : α → M) (p : Form (Option α)),
    Formula.Realize (Core.univ p) s ↔ ∀ a : M, Formula.Realize p (fun i => i.elim a s)

def existClause_type : Prop := ∀ {M : Type w} [L.Structure M] {α : Type}
    (s : α → M) (p : Form (Option α)),
    Formula.Realize (Core.exist p) s ↔ ∃ a : M, Formula.Realize p (fun i => i.elim a s)

def entailsAt_type : Prop := ∀ {M : Type w} [L.Structure M] [Nonempty M]
    (T : L.Theory) [M ⊨ T] {α : Type} (p : Form α) (s : α → M),
    Core.entails T p → Formula.Realize p s

end Specs.JointFoundations.FND02
