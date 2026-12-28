import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HIncSum

noncomputable section
open CategoryTheory P202.Cellular P202Specs.Topology SubgroupCover
open P202Specs.SingularChains (Chains)
open P202Specs.SpheresDisks (disk)
open P202Specs.RelativeSingularChains P202Specs.CellularChains
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
open Top03Specs.LocalSystem (transport fiber)
open JointTopology.LocalSystems (integral)
namespace JointTopology.Homotopy.HSerreCoBasis
open HCover.Spec HCellularCover
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev Generators := ∀ n : ℕ, Chains ℤ (disk n) n
variable {X : Type u} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X}
  {x : X} [CWStructure (Total x)] (η : Generators) (D : Lifted A x)

structure LiftBasis where
  o : ∀ n, Orientation.{u} n
  represents : ∀ n, Incidence.Splitting.Represents (referenceDiskPair n) n
    (HLayer.insertChain (HLayer.raiseChain n (η n))) (o n 1)
  b : ∀ n, Module.Basis (Index D.sub n) ℤ (C3_7.C D n)
  disk_eq : ∀ n c, b n c = (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
    (diskMap D.sub n c) (o n 1)
  equiv : ∀ n i g h, leftC D.act g n (b n (D.label n (i,h))) =
    b n (D.label n (i,g*h))

def center (n : ℕ) (c : Cell X n) := characteristic X n c (HLayer.origin n)
def liftedCenter (n : ℕ) (i : Index D.sub n) :=
  center n i.val

def pathOver (q : Total x) {y : X} (e : π x q = y) : PathClass x y :=
  e ▸ (show PathClass x (π x q) from q.2.out)

def centerPath (n : ℕ) (i : Index A n) (g : Pi1 X x) : PathClass x (center n i.val) :=
  pathOver (liftedCenter D n (D.label n (i,g))) (D.projects n i g (HLayer.origin n))

abbrev Values (L : integral.{v,u} X) (n : ℕ) := ∀ c : Cell X n, fiber L (center n c)

namespace Expected
def basis : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X}
    {x : X} [CWStructure (Total x)] (η : Generators) (D : Lifted A x),
    (∀ n, HLayer.Fundamental n (η n)) → Nonempty (LiftBasis η D)

def centers : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X}
    {x : X} [CWStructure (Total x)] (D : Lifted A x) (n : ℕ) (i : Index A n),
    (∀ g, mkClass ⊥ (centerPath D n i g) = liftedCenter D n (D.label n (i,g))) ∧
    (∀ g h, centerPath D n i (g*h) = (pathClass g).trans (centerPath D n i h)) ∧
    ∀ q : Total x, π x q = center n i.val →
      ∃! j : Index D.sub n, ((D.label n).symm j).1 = i ∧ liftedCenter D n j = q

def coordinates : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X}
    {x : X} [CWStructure (Total x)] {η : Generators} {D : Lifted A x}
    (B : LiftBasis η D) (hA : A.carrier = ∅) (L : integral.{v,u} X) (n : ℕ),
    (∃ k : Index A n ≃ Cell X n, ∀ i, k i = i.val) ∧
    ∃ e : ↥(C3_7.equivariant D L n) ≃+ Values L n,
      (∀ f i g, e f i.val = transport L (centerPath D n i g)
        (f.val (B.b n (D.label n (i,g))))) ∧
      ∀ z i g, (e.symm z).val (B.b n (D.label n (i,g))) =
        (transport L (centerPath D n i g)).symm (z i.val)
end Expected
end JointTopology.Homotopy.HSerreCoBasis
