import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Families

universe u v
namespace PC2D1.TOP01.Expected

def pointwise_eq_compactOpen_onType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] {Y : Type v} [UniformSpace Y]
    (A : Set C(X, Y)), EqOnCompacts (J '' A) →
    TopologicalSpace.induced (Subtype.val : A → C(X, Y)) (pointwiseTopology X Y) =
      TopologicalSpace.induced (Subtype.val : A → C(X, Y)) ContinuousMap.compactOpen

end PC2D1.TOP01.Expected
