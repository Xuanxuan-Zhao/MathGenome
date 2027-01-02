import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Families

universe u v

namespace PC2D1.TOP01.Expected

def isCompact_productClosure : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y] [T2Space Y]
    (F : Set C(X, Y)),
    (∀ x : X, IsCompact (closure ((fun f : C(X, Y) => f x) '' F))) →
      IsCompact (productClosure F)

end PC2D1.TOP01.Expected
