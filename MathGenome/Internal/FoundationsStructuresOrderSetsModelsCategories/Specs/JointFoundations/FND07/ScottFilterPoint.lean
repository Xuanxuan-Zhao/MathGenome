import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.Sobriety
import Mathlib.Topology.Sets.Opens
import Mathlib.Order.Zorn

open TopologicalSpace
universe u

namespace Specs.JointFoundations.FND07

def scottFilterPoint : Prop :=
  ∀ {X : Type u} [TopologicalSpace X],
    (∀ S : Set (Opens X),
      (∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ W ∈ S, ∀ U ∈ c, U ≤ W) →
      ∃ W, Maximal (· ∈ S) W) →
    sober X →
    ∀ F : Set (Opens X), ⊤ ∈ F → IsUpperSet F →
    (∀ U ∈ F, ∀ W ∈ F, U ⊓ W ∈ F) → ⊥ ∉ F →
    (∀ D : Set (Opens X), D.Nonempty → DirectedOn (· ≤ ·) D →
      sSup D ∈ F → ∃ U ∈ D, U ∈ F) →
    ∀ V : Opens X, V ∉ F → ∃ x : X, x ∉ V ∧ ∀ U ∈ F, x ∈ U

end Specs.JointFoundations.FND07
