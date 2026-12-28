import Mathlib.Data.Set.Basic

namespace Specs.JointFoundations.FND01

universe u

def PeanoType := (P : Type u) → P → (P → P) → Prop

/-- The Peano conditions of FND01-D01-01, with induction over all subsets. -/
def Peano (P : Type u) (z : P) (s : P → P) : Prop :=
  Function.Injective s ∧
  (∀ x, s x ≠ z) ∧
  ∀ S : Set P, z ∈ S → (∀ x ∈ S, s x ∈ S) → S = Set.univ

end Specs.JointFoundations.FND01
