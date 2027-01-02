import Mathlib.Topology.Instances.CantorSet

universe u

/-- The surjection of TOP-01 Lemma 3.5, with the uniform continuity
established in its proof, on the real middle-thirds set. -/
def Specs.PC2D1.TOP01.cantorOnto : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X],
    ∃ f : cantorSet → X, UniformContinuous f ∧ Function.Surjective f
