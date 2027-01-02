import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Families

universe u v
namespace PC2D1.TOP01.Expected

def compactNecessityType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X]
    {Y : Type v} [UniformSpace Y] [T2Space Y] {H : Set C(X, Y)},
    IsCompact H →
      IsClosed (J '' H) ∧
      (∀ x : X, IsCompact ((fun f : C(X, Y) => f x) '' H)) ∧
      EqOnCompacts (J '' H)

end PC2D1.TOP01.Expected
