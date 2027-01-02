import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.MetricSpace.Basic

namespace PC2D1.TOP01.G3_8.Expected
universe u v

def convexTargets : Prop :=
  ∀ {L : Type v} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    [T2Space L] [ContinuousAdd L] [ContinuousSMul ℝ L] [LocallyConvexSpace ℝ L]
    (Q : Set L), Q.Nonempty → Convex ℝ Q →
    ∀ {X : Type u} [MetricSpace X] (A : Set X), IsClosed A →
      ∀ f : A → Q, Continuous f →
        ∃ F : X → Q, Continuous F ∧ ∀ a : A, F a.val = f a

end PC2D1.TOP01.G3_8.Expected
