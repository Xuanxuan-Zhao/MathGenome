import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Sizes

namespace JointFoundations.FND02.Core

variable {α : Type}
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

/-- Every tail of d contains a point of s ∩ d. No restriction on s outside d. -/
def unboundedBelow (d s : α) : Form α :=
  ball d (bex (some d) (mem none (↑₂ s) ⊓
    (ordinalLt (some none) none ⊔ eq (some none) none)))

def unbounded (a s : α) : Form α :=
  nonzeroLimit a ⊓ cofinalSubset a s

def closed (a s : α) : Form α :=
  nonzeroLimit a ⊓ subset s a ⊓ ball a
    ((nonzeroLimit none ⊓ unboundedBelow none (some s)).imp (mem none (some s)))

def club (a s : α) : Form α :=
  closed a s ⊓ unbounded a s

/-- Stationarity of s ∩ a, tested directly against clubs contained in a. -/
def stationaryBelow (a s : α) : Form α :=
  nonzeroLimit a ⊓ univ ((club (some a) none).imp
    (bex none (mem none (↑₂ s))))

def stationary (a s : α) : Form α :=
  subset s a ⊓ stationaryBelow a s

/-- t is the diagonal intersection of the k-indexed family f.
Inside the existential the slots are f(i), i, δ. -/
def diagonalIntersection (k f t : α) : Form α :=
  ordinal k ⊓ functionGraph f k ⊓ univ ((mem none (some t)).iff
    (mem none (some k) ⊓ ball none (exist
      (eval (↑₃ f) (some none) none ⊓ mem (↑₂ none) none))))

/-- s = E^k_m. -/
def cofinalitySet (k m s : α) : Form α :=
  ordinal k ⊓ univ ((mem none (some s)).iff
    (mem none (some k) ⊓ cofinality none (some m)))

def uncountableCofinality (a : α) : Form α :=
  exist (cofinality (some a) none ⊓
    exist (omegaSet none ⊓ ordinalLt none (some none)))

def reflects (k s : α) : Form α :=
  ordinal k ⊓ subset s k ⊓ bex k
    (uncountableCofinality none ⊓ stationaryBelow none (some s))

end JointFoundations.FND02.Core

open JointFoundations.FND02
namespace Specs.JointFoundations.FND02
def unboundedBelow_type := ∀ {α : Type}, α → α → Form α
def unbounded_type := ∀ {α : Type}, α → α → Form α
def closed_type := ∀ {α : Type}, α → α → Form α
def club_type := ∀ {α : Type}, α → α → Form α
def stationaryBelow_type := ∀ {α : Type}, α → α → Form α
def stationary_type := ∀ {α : Type}, α → α → Form α
def diagonalIntersection_type := ∀ {α : Type}, α → α → α → Form α
def cofinalitySet_type := ∀ {α : Type}, α → α → α → Form α
def uncountableCofinality_type := ∀ {α : Type}, α → Form α
def reflects_type := ∀ {α : Type}, α → α → Form α
end Specs.JointFoundations.FND02
