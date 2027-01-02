import Mathlib.Topology.MetricSpace.Defs

universe u v

/-- TOP-01, Lemma 1.8, in the metric ε-δ formulation. -/
def Specs.PC2D1.TOP01.compactUniformContinuity : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    (f : X → Y), Continuous f →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : X, dist x y < δ → dist (f x) (f y) < ε
