import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCWStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HAttConn

open P202.Cellular Set
universe u
namespace JointTopology.Homotopy.C2_2.Spec
open HReplacements.Spec HRel.Spec HPi.Spec

/-- In a CW pair the new cells are exactly those outside the subcomplex.
Containing the whole lower skeleton imposes the dimension bound. -/
def extension {A X : Type u} [TopologicalSpace A] [CWStructure A] [TopologicalSpace X]
    (f : C(A,X)) (d : ℕ) : Prop :=
  ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CWStructure Z)
    (i : C(A,Z)) (g : C(Z,X)), HCWGlueSpec.SubcomplexMap i ∧
      skeletonLT Z d ⊆ range i ∧ g.comp i = f ∧ weakEquivalence g

def relative : Prop :=
  ∀ (A X : Type u) [TopologicalSpace A] [CWStructure A] [TopologicalSpace X]
    [HCG.Spec.Generated X] (f : C(A,X)) (d : ℕ), 1 ≤ d →
    relativeConnected (d-1) (range (cylinderIn f)) → extension f d

/-- Use one vertex per path component. The second choice of starting dimension
applies whenever the fundamental groups vanish, in particular to a simply
connected component taken as the target. -/
def absolute : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [HCG.Spec.Generated X] (d : ℕ),
    (d = 1 ∨ (d = 2 ∧ ∀ x : X, Subsingleton (positivePi 0 X x))) →
    ∃ (A : Type u) (_ : TopologicalSpace A) (_ : CWStructure A) (f : C(A,X)),
      skeleton A 0 = univ ∧ Function.Bijective (fun a => componentPoint (f a)) ∧
      extension f d

def attachments : Prop :=
  HAttConn.Spec.connectivity.{u} ∧ HAttConn.Spec.stagedConnectivity.{u}

end JointTopology.Homotopy.C2_2.Spec
