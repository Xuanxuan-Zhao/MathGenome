import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi

open P202.Cellular
universe u
namespace JointTopology.Homotopy.C2_3.Spec

def whitehead : Prop :=
  ∀ {U : Type u} {V : Type u} [TopologicalSpace U] [TopologicalSpace V]
    [CWStructure U] [CWStructure V] (f : C(U,V)),
    HPi.Spec.weakEquivalence f → P202Specs.Topology.HasHomotopyInverse f

def whiteheadBased : Prop :=
  ∀ {U : Type u} {V : Type u} [TopologicalSpace U] [TopologicalSpace V]
    [CWStructure U] [CWStructure V] (f : C(U,V)),
    HPi.Spec.weakEquivalence f →
    ∀ (x : U) (y : V), x ∈ skeleton U 0 → y ∈ skeleton V 0 → f x = y →
    ∃ g : C(V,U), g y = x ∧
      (g.comp f).HomotopicRel (ContinuousMap.id U) {x} ∧
      (f.comp g).HomotopicRel (ContinuousMap.id V) {y}

end JointTopology.Homotopy.C2_3.Spec
