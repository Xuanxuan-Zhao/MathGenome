import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OrderData
import Mathlib.Order.Bounds.Lattice
import Mathlib.Order.Closure

universe u

namespace Specs.JointFoundations.FND07

def cutClosure (P : Type u) [PartialOrder P] : ClosureOperator (Set P) :=
  (gc_upperBounds_lowerBounds (α := P)).closureOperator

def cutClosureType := ∀ (P : Type u) [PartialOrder P], ClosureOperator (Set P)

def polars_antitoneType : Prop :=
  ∀ {P : Type u} [PartialOrder P],
    Antitone (upperBounds : Set P → Set P) ∧ Antitone (lowerBounds : Set P → Set P)

def polar_iffType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (A B : Set P),
    A ⊆ lowerBounds B ↔ B ⊆ upperBounds A

def cutClosure_applyType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (A : Set P),
    cutClosure P A = lowerBounds (upperBounds A)

def cutClosure_lawsType : Prop :=
  ∀ {P : Type u} [PartialOrder P],
    Monotone (cutClosure P) ∧ (∀ A : Set P, A ⊆ cutClosure P A) ∧
      ∀ A : Set P, cutClosure P (cutClosure P A) = cutClosure P A

def cutClosure_fixed_iffType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (A : Set P),
    cutClosure P A = A ↔ ∃ B : Set P, A = lowerBounds B

def principalLower_fixedType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (p : P),
    principalLower p = lowerBounds {p} ∧ cutClosure P (principalLower p) = principalLower p

end Specs.JointFoundations.FND07
