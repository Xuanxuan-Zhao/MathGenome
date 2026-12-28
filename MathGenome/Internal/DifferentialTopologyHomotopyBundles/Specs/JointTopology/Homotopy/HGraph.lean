import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.AttachedCellPresentations

open P202.Cellular P202Specs.Topology
universe u

namespace JointTopology.HGraphSpec

/-- The edge presentation at any basepoint. The data record the connected
one-skeleton, maximal tree, tree paths, oriented edge basis and based
attaching words. The isomorphism realizes the generators in the ambient space. -/
def cwPresentation : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X], ConnectedSpace X → ∀ x : X,
    ∃ D : OneSkeletonPresentation X x,
      ∃ e : PresentedGroup (Set.range D.relator) ≃* Pi1 X x,
        ∀ j, e (PresentedGroup.of j) = D.ambientGenerator j

end JointTopology.HGraphSpec
