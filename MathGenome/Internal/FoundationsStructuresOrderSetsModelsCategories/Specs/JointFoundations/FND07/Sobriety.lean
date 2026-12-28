import Mathlib.Topology.Irreducible

namespace Specs.JointFoundations.FND07

universe u

def irreducibleClosedType :=
  ∀ {X : Type u} [TopologicalSpace X], Set X → Prop

def irreducibleClosed {X : Type u} [TopologicalSpace X] (F : Set X) : Prop :=
  IsClosed F ∧ IsIrreducible F

def soberType :=
  ∀ (X : Type u) [TopologicalSpace X], Prop

def sober (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ F : Set X, irreducibleClosed F → ∃! x : X, closure {x} = F

end Specs.JointFoundations.FND07
