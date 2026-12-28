import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HReplacements
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi

universe u
namespace JointTopology.Homotopy.HFiberWeak.Spec
open HCG HCG.Spec HReplacements.Spec

abbrev Fiber {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E,B)) (b : B) := kSubspace {x | p x = b}

def weakType : Prop :=
  ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (p : C(E,B)), C1_5.Spec.IsSerreFibration p →
    ∀ b : B, ∃ j : C(Fiber p b, hofib p b),
      (∀ x, (forgetK (j x)).val = constantPath p (forgetK x).val) ∧
      HPi.Spec.weakEquivalence j

end JointTopology.Homotopy.HFiberWeak.Spec
