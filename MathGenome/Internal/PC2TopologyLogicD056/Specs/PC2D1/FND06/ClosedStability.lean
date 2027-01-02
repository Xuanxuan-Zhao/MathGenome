import Mathlib.Topology.Bases
import Mathlib.Topology.Sets.Closeds
import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import Mathlib.SetTheory.Cardinal.Aleph

namespace PC2D1.FND06.ClosedStability.Expected
open TopologicalSpace Ordinal OrdinalApprox
universe u

/-- The closed-set infimum at a nonzero limit is intersection. -/
def closed_stability : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    (D : Closeds X →o Closeds X), (∀ K, D K ≤ K) → ∀ F : Closeds X,
    let A := gfpApprox D F
    A 0 = F ∧
    (∀ a, A (a + 1) = D (A a)) ∧
    (∀ a, Order.IsSuccLimit a → (A a : Set X) = ⋂ b : Set.Iio a, (A b : Set X)) ∧
    Antitone A ∧
    ∃ a < ω₁, D (A a) = A a ∧ ∀ b ≥ a, A b = A a

end PC2D1.FND06.ClosedStability.Expected
