import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Families

universe u v
namespace PC2D1.TOP01.Expected

def eqOnCompacts_closureType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y]
    {A : Set (X → Y)}, EqOnCompacts A → EqOnCompacts (closure A)

def continuousOn_of_mem_closureType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y]
    {A : Set (X → Y)}, EqOnCompacts A → ∀ {g : X → Y}, g ∈ closure A →
    ∀ {K : Set X}, IsCompact K → ContinuousOn g K

end PC2D1.TOP01.Expected
