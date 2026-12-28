import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.OrderData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C01_03
import Mathlib.Order.Bounds.Basic

universe u

namespace JointFoundations.FND07

def cutClosure (P : Type u) [PartialOrder P] : ClosureOperator (Set P) :=
  Specs.JointFoundations.FND07.cutClosure P

variable {P : Type u} [PartialOrder P]

theorem polars_antitone :
    Antitone (upperBounds : Set P → Set P) ∧ Antitone (lowerBounds : Set P → Set P) :=
  ⟨fun _ _ h => upperBounds_mono_set h, fun _ _ h => lowerBounds_mono_set h⟩

theorem polar_iff (A B : Set P) : A ⊆ lowerBounds B ↔ B ⊆ upperBounds A :=
  (gc_upperBounds_lowerBounds A (OrderDual.toDual B)).symm

theorem cutClosure_apply (A : Set P) :
    cutClosure P A = lowerBounds (upperBounds A) := rfl

theorem cutClosure_laws :
    Monotone (cutClosure P) ∧ (∀ A : Set P, A ⊆ cutClosure P A) ∧
      ∀ A : Set P, cutClosure P (cutClosure P A) = cutClosure P A :=
  ⟨(cutClosure P).monotone, (cutClosure P).le_closure, (cutClosure P).idempotent⟩

theorem cutClosure_fixed_iff (A : Set P) :
    cutClosure P A = A ↔ ∃ B : Set P, A = lowerBounds B := by
  constructor
  · intro h
    exact ⟨upperBounds A, h.symm⟩
  · rintro ⟨B, rfl⟩
    exact (gc_upperBounds_lowerBounds (α := P)).u_l_u_eq_u (OrderDual.toDual B)

theorem principalLower_fixed (p : P) :
    principalLower p = lowerBounds {p} ∧ cutClosure P (principalLower p) = principalLower p :=
  ⟨lowerBounds_singleton.symm, (cutClosure_fixed_iff _).2 ⟨{p}, lowerBounds_singleton.symm⟩⟩

end JointFoundations.FND07
