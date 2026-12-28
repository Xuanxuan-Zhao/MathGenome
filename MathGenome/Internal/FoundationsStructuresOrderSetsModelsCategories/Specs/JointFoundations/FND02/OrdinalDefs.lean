import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Membership

open FirstOrder.Language
namespace JointFoundations.FND02

/-- The slots none and some none stand for the first and second arguments.
The remaining free variables are parameters. -/
abbrev BinaryForm (α : Type) := Form (Option (Option α))

namespace Core
variable {α β : Type}

local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

def relAt (r : BinaryForm α) (σ : α → β) (x y : β) : Form β :=
  Formula.relabel (fun i => i.elim x (fun j => j.elim y σ)) r

def memRel : BinaryForm α := mem none (some none)

def graphRel (r : α) : BinaryForm α := eval (↑₂ r) none (some none)

def membershipTransitive (a : α) : Form α := ball a (subset none (some a))

/-- Every nonempty subset b of a contains x with no y in b below x. -/
def wellFoundedOn (a : α) (r : BinaryForm α) : Form α :=
  univ ((subset none (some a) ⊓ (empty none).not).imp
    (bex none (ball (some none) (relAt r (fun i => ↑₃ i) none (some none)).not)))

def strictWellOrderOn (a : α) (r : BinaryForm α) : Form α :=
  wellFoundedOn a r ⊓
  ball a (relAt r some none none).not ⊓
  ball a (ball (some a) (eq (some none) none ⊔
    relAt r (fun i => ↑₂ i) (some none) none ⊔
    relAt r (fun i => ↑₂ i) none (some none))) ⊓
  ball a (ball (some a) (ball (↑₂ a)
    ((relAt r (fun i => ↑₃ i) (↑₂ none) (some none) ⊓
      relAt r (fun i => ↑₃ i) (some none) none).imp
      (relAt r (fun i => ↑₃ i) (↑₂ none) none))))

/-- For a set coding the relation itself require all entries to lie in a × a. -/
def relationOn (a r : α) : Form α :=
  ball r (bex (some a) (bex (↑₂ a) (pair (some none) none (↑₂ none))))

def strictWellOrder (a r : α) : Form α :=
  relationOn a r ⊓ strictWellOrderOn a (graphRel r)

def bijectionOn (f a b : α) : Form α :=
  functionGraph f a ⊓
  univ ((mem none (some b)).iff
    (bex (some a) (eval (↑₂ f) none (some none)))) ⊓
  ball b (ball (some a) (ball (↑₂ a)
    ((eval (↑₃ f) (some none) (↑₂ none) ⊓ eval (↑₃ f) none (↑₂ none)).imp
      (eq (some none) none))))

/-- Isomorphism of the restrictions of r and s to a and b respectively.
The innermost context, newest first, is v, u, y, x for f(x)=u, f(y)=v. -/
def relIso (a b f : α) (r s : BinaryForm α) : Form α :=
  bijectionOn f a b ⊓
  ball a (ball (some a) (ball (↑₂ b) (ball (↑₃ b)
    ((eval (↑₄ f) (↑₃ none) (some none) ⊓ eval (↑₄ f) (↑₂ none) none).imp
      ((relAt r (fun i => ↑₄ i) (↑₃ none) (↑₂ none)).iff
        (relAt s (fun i => ↑₄ i) (some none) none))))))

def ordinal (a : α) : Form α := membershipTransitive a ⊓ strictWellOrderOn a memRel

/-- Comparison on ordinal arguments. -/
def ordinalLt (a b : α) : Form α := mem a b

def ordinalZero (a : α) : Form α := empty a

def ordinalSucc (a b : α) : Form α := successor a b

def nonzeroLimit (a : α) : Form α :=
  ordinal a ⊓ (ordinalZero a).not ⊓ (bex a (ordinalSucc none (some a))).not

def orderType (a r o : α) : Form α :=
  strictWellOrder a r ⊓ ordinal o ⊓
    exist (relIso (some a) (some o) none (graphRel (some r)) memRel)

/-- On each ordinal input the defining formula has a unique value, an ordinal.
Its behavior outside the ordinal inputs is irrelevant. -/
def ordinalMap (g : BinaryForm α) : Form α :=
  univ ((ordinal none).imp (exist
    (ordinal none ⊓ relAt g (fun i => ↑₂ i) (some none) none ⊓
      univ ((relAt g (fun i => ↑₃ i) (↑₂ none) none).imp (eq none (some none))))))

/-- z is the union of the values on members of a, including the empty union. -/
def ordinalSupBelow (g : BinaryForm α) (a z : α) : Form α :=
  univ ((mem none (some z)).iff (bex (some a) (exist
    (relAt g (fun i => ↑₃ i) (some none) none ⊓ mem (↑₂ none) none))))

def ordinalIncreasing (g : BinaryForm α) : Form α :=
  univ ((ordinal none).imp (ball none (univ (univ
    ((relAt g (fun i => ↑₄ i) (↑₂ none) (some none) ⊓
      relAt g (fun i => ↑₄ i) (↑₃ none) none).imp (ordinalLt (some none) none))))))

def ordinalContinuous (g : BinaryForm α) : Form α :=
  univ ((nonzeroLimit none).imp (univ
    ((relAt g (fun i => ↑₂ i) (some none) none).imp
      (ordinalSupBelow (Formula.relabel (Option.map (Option.map (fun i => ↑₂ i))) g)
        (some none) none))))

def normalOrdinalMap (g : BinaryForm α) : Form α :=
  ordinalMap g ⊓ ordinalIncreasing g ⊓ ordinalContinuous g

end Core
end JointFoundations.FND02

open JointFoundations.FND02
namespace Specs.JointFoundations.FND02
def relAt_type := ∀ {α β : Type}, BinaryForm α → (α → β) → β → β → Form β
def memRel_type := ∀ {α : Type}, BinaryForm α
def graphRel_type := ∀ {α : Type}, α → BinaryForm α
def membershipTransitive_type := ∀ {α : Type}, α → Form α
def ordinal_type := ∀ {α : Type}, α → Form α
def ordinalZero_type := ∀ {α : Type}, α → Form α
def nonzeroLimit_type := ∀ {α : Type}, α → Form α
def wellFoundedOn_type := ∀ {α : Type}, α → BinaryForm α → Form α
def strictWellOrderOn_type := ∀ {α : Type}, α → BinaryForm α → Form α
def relationOn_type := ∀ {α : Type}, α → α → Form α
def strictWellOrder_type := ∀ {α : Type}, α → α → Form α
def ordinalLt_type := ∀ {α : Type}, α → α → Form α
def ordinalSucc_type := ∀ {α : Type}, α → α → Form α
def bijectionOn_type := ∀ {α : Type}, α → α → α → Form α
def orderType_type := ∀ {α : Type}, α → α → α → Form α
def relIso_type := ∀ {α : Type}, α → α → α → BinaryForm α → BinaryForm α → Form α
def ordinalMap_type := ∀ {α : Type}, BinaryForm α → Form α
def ordinalIncreasing_type := ∀ {α : Type}, BinaryForm α → Form α
def ordinalContinuous_type := ∀ {α : Type}, BinaryForm α → Form α
def normalOrdinalMap_type := ∀ {α : Type}, BinaryForm α → Form α
def ordinalSupBelow_type := ∀ {α : Type}, BinaryForm α → α → α → Form α
end Specs.JointFoundations.FND02
