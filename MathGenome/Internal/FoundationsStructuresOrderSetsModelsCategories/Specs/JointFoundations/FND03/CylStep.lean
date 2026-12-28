import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Cells

open FirstOrder Set JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03

def cylindricalStep_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] {A : Set M} {m : ℕ},
    OMinimal L M → decompositionAt_value L A m → uniformFinitenessAt_value L A m →
    ∀ S : Set (Set (Power M (m+1))), S.Finite → (∀ D ∈ S, A.Definable L D) →
      ∃ P, Cylindrical L A P ∧ ∀ D ∈ S, Compatible P D

end Specs.JointFoundations.FND03
