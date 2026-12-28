import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CW
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CellTopology
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SubgroupCoverConstruction
import Mathlib.Topology.Homotopy.LocallyContractible

open P202.Cellular Set Topology
universe u v
namespace JointTopology.CWTopologySpec

def closed : Prop := P202Specs.Topology.CellTopology.subcomplexClosed.{u}
def weak : Prop := P202Specs.Topology.CellTopology.subcomplexWeakTopology.{u}
def compact : Prop := P202Specs.Topology.CellTopology.compactContainedInFiniteSubcomplex.{u}
def compactMap : Prop := P202Specs.Topology.CellTopology.compactImageFiniteSupport.{u,v}
def finiteClosure : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (n : ℕ) (c : Cell X n),
    ∃ L : Subcomplex X, L.IsFinite ∧ closure (openCell X n c) ⊆ L.carrier

def induced : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X),
    ∃ (_ : CWStructure A) (e : ∀ n, A.cells n ≃ Cell A n),
      ∀ n c z, (characteristic A n (e n c) z).val = characteristic X n c.val z

def stages : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X],
    skeleton X (-1) = ∅ ∧ skeletonLT X 0 = ∅ ∧
    (∀ n : ℕ, skeleton X n = skeletonLT X (n+1)) ∧
    ∀ n, IsQuotientMap (attachmentProjection X CWStructure.boundary_lands n)

def relativeStages : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X),
    ∃ R : RelativeCWAttachment X A.carrier,
      (∀ n, R.stage n = A.carrier ∪ skeletonLT X n) ∧
      ∀ n, ∃ e : {c : Cell X n // c ∉ A.cells n} ≃ (R.layer n).Index,
        ∀ c z, ((R.layer n).disk (e c) z).val = characteristic X n c.val z

def localContractibility : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X], LocallyContractibleSpace X
def localPaths : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X], LocallyPathConnectedSpace X
def semilocal : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X],
    P202Specs.Topology.SemilocallySimplyConnected X
end JointTopology.CWTopologySpec
