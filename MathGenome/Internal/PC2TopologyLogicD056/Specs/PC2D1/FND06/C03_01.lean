import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ClosedStability
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CantorInOpen
import Mathlib.Topology.DerivedSet

namespace PC2D1.FND06.C03_01.Expected
open Ordinal PC2D1.FND05.SequenceTrees
universe u

/-- The complement is the remainder. Every stage is closed, so taking
the derived set removes precisely the isolated points. -/
def perfect_kernel : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X],
    ∃ K : Set X, Perfect K ∧ Kᶜ.Countable ∧
      (∀ L : Set X, Perfect L → Lᶜ.Countable → L = K) ∧
      ∃ A : Ordinal.{u} → Set X, A 0 = Set.univ ∧
        (∀ a, IsClosed (A a)) ∧ (∀ a, A (a + 1) = derivedSet (A a)) ∧
        (∀ a, Order.IsSuccLimit a → A a = ⋂ b : Set.Iio a, A b) ∧
        ∃ a < ω₁, ∀ b ≥ a, A b = K

def cantor_copy : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [PerfectSpace X] [Nonempty X],
    ∃ f : Cantor → X, Topology.IsEmbedding f

end PC2D1.FND06.C03_01.Expected
