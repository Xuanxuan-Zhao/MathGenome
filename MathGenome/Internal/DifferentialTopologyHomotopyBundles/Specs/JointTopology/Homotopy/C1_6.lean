import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPrism
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCells

open P202.Cellular
open scoped unitInterval
universe u v w
namespace JointTopology.Homotopy.C1_6.Spec

def disk : Prop := HPrism.Spec.relativeDiskLiftType.{u,v}

/-- The product with the compact interval and the closed union of faces
carry their ordinary product and subspace topologies. -/
def faces {X : Type w} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X) :
    Set (X × I) := {z | z.2 = 0 ∨ z.1 ∈ A.carrier}

def cw : Prop :=
  ∀ {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [HCG.Spec.Generated E] [HCG.Spec.Generated B] (p : C(E,B)),
    C1_5.Spec.IsSerreFibration p →
    ∀ (X : Type w) [TopologicalSpace X] [CWStructure X] (A : Subcomplex X)
      (h : C(X × I,B)) (g : C(↥(faces A),E)),
      (∀ z, p (g z) = h z.val) →
      ∃ H : C(X × I,E), (∀ z : faces A, H z.val = g z) ∧ ∀ z, p (H z) = h z

def cofibration : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (A : Subcomplex X),
    ∃ (_ : HCG.Spec.Generated X) (_ : HCG.Spec.Generated A),
      C1_5.Spec.IsCofibration.{u,u,v} (CWSpec.inclusion X A)

end JointTopology.Homotopy.C1_6.Spec
