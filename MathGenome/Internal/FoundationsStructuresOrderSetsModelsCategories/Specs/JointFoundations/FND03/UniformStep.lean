import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RegularFibers

open FirstOrder Set JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03

def uniformStep_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {m : ℕ},
    (2 ≤ m → decompositionAt_value L A m ∧
      ∀ n < m, uniformFinitenessAt_value L (univ : Set M) n) →
    uniformFinitenessAt_value L A m

end Specs.JointFoundations.FND03
