import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Families

universe u v
namespace PC2D1.TOP01.Expected

def ascoli_iff : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y] [T2Space Y]
    (F : Set C(X, Y)), IsKSpace X →
    (IsCompact (compactOpenClosure F) ↔
      (∀ x : X, IsCompact (closure ((fun f : C(X, Y) => f x) '' F))) ∧
      EqOnCompacts (J '' F))

def ascoli_closures : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y] [T2Space Y]
    (F : Set C(X, Y)), IsKSpace X →
    (∀ x : X, IsCompact (closure ((fun f : C(X, Y) => f x) '' F))) →
    EqOnCompacts (J '' F) →
    J '' compactOpenClosure F = productClosure F ∧
    J '' pointwiseClosure F = productClosure F ∧
    (IsCompact F ↔ IsClosed (J '' F)) ∧
    (IsCompact F ↔ @IsClosed _ (pointwiseTopology X Y) F)

end PC2D1.TOP01.Expected
