import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.BadHeight

open Set FirstOrder JointFoundations.FND03 JointFoundations.FND03.Planar
universe u v w
namespace Specs.JointFoundations.FND03

def finiteBadBases_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {Y : Set (M × M)}, A.Definable₂ L Y →
    (∀ x : M, {y | (x,y) ∈ Y}.Finite) →
    {a | ∃ b, ¬ good Y a b}.Finite

def planarBound_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {Y : Set (M × M)}, A.Definable₂ L Y →
    (∀ x : M, {y | (x,y) ∈ Y}.Finite) →
    ∃ N : ℕ, ∀ x : M, {y | (x,y) ∈ Y}.ncard ≤ N

end Specs.JointFoundations.FND03
