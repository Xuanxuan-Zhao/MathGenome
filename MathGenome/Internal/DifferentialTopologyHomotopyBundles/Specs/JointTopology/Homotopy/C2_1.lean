import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMarkedDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_6

open P202.Cellular
universe u v
namespace JointTopology.Homotopy.C2_1.Spec

/-- Only components hit by f matter. The index n of relativePi denotes degree n+1. -/
def compression : Prop :=
  ∀ (K : Type u) [TopologicalSpace K] [CWStructure K] (L : Subcomplex K)
    (X : Type v) [TopologicalSpace X] [HCG.Spec.Generated X] (A : Set X)
    (f : C(K,X)), Set.MapsTo f L.carrier A →
    (∀ k, ∃ a : A, Joined (f k) a.val) →
    (∀ n (c : Cell K (n+1)), c ∉ L.cells (n+1) →
      ∀ a : A, (∃ k, Joined (f k) a.val) → Subsingleton (HRel.Spec.relativePi n A a)) →
    ∃ g : C(K,X), Set.range g ⊆ A ∧ ContinuousMap.HomotopicRel f g L.carrier

def componentWarning : Prop :=
  ∀ (X : Type v) [TopologicalSpace X] (x y : X), ¬ Joined x y →
    ¬ ContinuousMap.Homotopic (ContinuousMap.const Unit x) (ContinuousMap.const Unit y)

end JointTopology.Homotopy.C2_1.Spec
