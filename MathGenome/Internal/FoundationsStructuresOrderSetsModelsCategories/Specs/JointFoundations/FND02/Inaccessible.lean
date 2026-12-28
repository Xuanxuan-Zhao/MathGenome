import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Stationarity

namespace JointFoundations.FND02.Core

variable {α : Type}

def uncountableRegular (k : α) : Form α :=
  regularCardinal k ⊓ bex k (omegaSet none)

/-- An uncountable regular cardinal which is no cardinal's successor. -/
def weaklyInaccessible (k : α) : Form α :=
  uncountableRegular k ⊓ ball k (successorCardinal none (some k)).not

/-- The inner witness below k is the cardinal 2^μ for the outer variable μ. -/
def strongLimit (k : α) : Form α :=
  initialOrdinal k ⊓ ball k ((initialOrdinal none).imp
    (bex (some k) (twoPower (some none) none)))

def stronglyInaccessible (k : α) : Form α :=
  uncountableRegular k ⊓ strongLimit k

/-- s consists of exactly the strongly inaccessible cardinals below k. -/
def inaccessiblesBelow (k s : α) : Form α :=
  univ ((mem none (some s)).iff (mem none (some k) ⊓ stronglyInaccessible none))

def mahlo (k : α) : Form α :=
  stronglyInaccessible k ⊓ exist
    (inaccessiblesBelow (some k) none ⊓ stationary (some k) none)

end JointFoundations.FND02.Core

open JointFoundations.FND02
namespace Specs.JointFoundations.FND02

def uncountableRegular_type := ∀ {α : Type}, α → Form α
def weaklyInaccessible_type := ∀ {α : Type}, α → Form α
def strongLimit_type := ∀ {α : Type}, α → Form α
def stronglyInaccessible_type := ∀ {α : Type}, α → Form α
def inaccessiblesBelow_type := ∀ {α : Type}, α → α → Form α
def mahlo_type := ∀ {α : Type}, α → Form α

end Specs.JointFoundations.FND02
