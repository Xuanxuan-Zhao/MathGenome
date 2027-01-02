import Mathlib.Topology.MetricSpace.Basic

universe u v

def Specs.PC2D1.TOP01.completeMetricBaire : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] {ι : Type v} [Countable ι]
    {G : ι → Set X}, (∀ i, IsOpen (G i)) → (∀ i, Dense (G i)) → Dense (⋂ i, G i)
