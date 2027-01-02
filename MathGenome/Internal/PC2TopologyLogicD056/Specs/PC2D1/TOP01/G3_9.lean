import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Algebra

namespace PC2D1.TOP01.G3_9.Expected
universe u
open scoped BoundedContinuousFunction

def simultaneousScalarExtension : Prop :=
  ∀ {X : Type u} [MetricSpace X] (A : Set X), A.Nonempty → IsClosed A →
    ∃ E : C(↥A, ℝ) →ₗ[ℝ] C(X, ℝ),
      (∀ (f : C(↥A, ℝ)) (a : A), E f a.val = f a) ∧
      (∀ f : C(↥A, ℝ), (∀ a, 0 ≤ f a) → ∀ x, 0 ≤ E f x) ∧
      (∀ c : ℝ, E (ContinuousMap.const ↥A c) = ContinuousMap.const X c) ∧
      ∃ B : (↥A →ᵇ ℝ) →ₗ[ℝ] (X →ᵇ ℝ),
        ∀ f, (B f).toContinuousMap = E f.toContinuousMap ∧ ‖B f‖ = ‖f‖

end PC2D1.TOP01.G3_9.Expected
