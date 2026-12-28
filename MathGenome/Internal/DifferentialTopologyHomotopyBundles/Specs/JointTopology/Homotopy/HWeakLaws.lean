import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi

universe u v w
namespace JointTopology.Homotopy.HWeakLaws.Spec
open HPi.Spec P202Specs.Topology

def twoOfThree : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)),
    (weakEquivalence f → weakEquivalence g → weakEquivalence (g.comp f)) ∧
    (weakEquivalence g → weakEquivalence (g.comp f) → weakEquivalence f) ∧
    (weakEquivalence f → weakEquivalence (g.comp f) → weakEquivalence g)

def homotopyInvariant : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)}, f.Homotopic g → (weakEquivalence f ↔ weakEquivalence g)

def ofHomotopyInverse : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X,Y)}, HasHomotopyInverse f → weakEquivalence f

end JointTopology.Homotopy.HWeakLaws.Spec
