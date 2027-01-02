import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Path

universe u

namespace PC2D1.TOP01

/-- A continuum as in TOP-01, Definition 3.1. -/
def Continuum (X : Type u) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ CompactSpace X ∧ ConnectedSpace X ∧ T2Space X

/-- A Peano continuum, with metrizability for the given topology. -/
def Peano (X : Type u) [TopologicalSpace X] : Prop :=
  Continuum X ∧ TopologicalSpace.MetrizableSpace X ∧ LocallyConnectedSpace X

end PC2D1.TOP01

namespace Specs.PC2D1.TOP01.G3_1

def SpacePredicate := ∀ (X : Type u) [TopologicalSpace X], Prop

def ConnectedOpenBasis : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], LocallyConnectedSpace X ↔
    TopologicalSpace.IsTopologicalBasis {s : Set X | IsOpen s ∧ IsConnected s}

def PathCharacterization : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (a b : X) (f : unitInterval → X),
    (∃ γ : Path a b, (γ : unitInterval → X) = f) ↔
      Continuous f ∧ f 0 = a ∧ f 1 = b

end Specs.PC2D1.TOP01.G3_1
