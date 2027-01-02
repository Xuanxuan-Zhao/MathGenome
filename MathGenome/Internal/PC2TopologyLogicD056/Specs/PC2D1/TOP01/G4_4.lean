import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Families

universe u v
namespace PC2D1.TOP01.Expected

def pointwiseClosure_on_compacts : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y]
    {A : Set (X → Y)}, EqOnCompacts A →
      EqOnCompacts (closure A) ∧ (IsKSpace X → ∀ g ∈ closure A, Continuous g)

end PC2D1.TOP01.Expected
