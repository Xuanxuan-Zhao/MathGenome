import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Metrizable.Basic

universe u

def Specs.PC2D1.TOP01.hahnMazurkiewicz : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [Nonempty X] [TopologicalSpace.MetrizableSpace X],
    (∃ f : unitInterval → X, Continuous f ∧ Function.Surjective f) ↔
      CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X
