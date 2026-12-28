import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellularCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HAttachBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLayerMap

noncomputable section
open CategoryTheory P202.Cellular P202Specs.RelativeSingularChains
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
open JointTopology.Incidence JointTopology.Incidence.Splitting
universe u
namespace JointTopology.Homotopy.HSerreLifts
open HCover.Spec HCellularCover HAttachBoundary HLayer
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev ChainsByDim := ∀ p, Ori p

def diskClass (η : ChainsByDim) (p : ℕ) : (H.{u} p).obj (disk p) := by
  classical
  exact if h : ∃ z, Represents (disk.{u} p) p (insertChain (raiseChain p (η p))) z
    then h.choose else 0

variable {X : Type u} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X}
  {x : X} [CWStructure (Total x)] (L : Lifted A x) {p : ℕ}

def gen (η : ChainsByDim) (c : Index L.sub p) : group L.sub ℤ ℤ p :=
  (H p).map (diskMap L.sub p c) (diskClass η p)

def center (c : Index L.sub p) := characteristic (Total x) p c.val (origin p)

def Above (c : Index L.sub p) (a : Cell X p) : Prop :=
  ∀ z, π x (characteristic (Total x) p c.val z) = characteristic X p a z

namespace Spec
def liftedBasis : Prop :=
  ∀ (η : ChainsByDim), (∀ p, Fundamental p (η p)) →
    (∀ p, Represents (disk.{u} p) p (insertChain (raiseChain p (η p))) (diskClass η p) ∧
      ∃ o : Orientation.{u} p, o 1 = diskClass η p) ∧
    ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
      {A : Subcomplex X} {x : X} [CWStructure (Total x)] (L : Lifted A x),
      A.carrier = ∅ → ∀ p, ∃ b : Module.Basis (Index L.sub p) ℤ (group L.sub ℤ ℤ p),
        ∀ c, b c = gen L η c

def liftedBoundary : Prop :=
  ∀ (η : ChainsByDim), (∀ p, Fundamental p (η p)) →
    ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
      {A : Subcomplex X} {x : X} [CWStructure (Total x)] (L : Lifted A x),
      A.carrier = ∅ → ∀ {m n : ℕ} {a : Cell X (m+1)} (N : Normalization a n)
      (w : Fin n → ℤ), Signs N (η _) (fun _ => η m) w → Lifts N →
      ∀ c : Index L.sub (m+1), Above L c a →
      ∃ d : Fin n → Index L.sub m,
        (∀ i, Above L (d i) (N.c i) ∧ ∃ γ : Path (center L c) (center L (d i)),
          ∀ r, π x (γ r) = route N i r) ∧
        CellChains.boundary L.sub ℤ ℤ m (gen L η c) = ∑ i, w i • gen L η (d i)

def liftedPush : Prop :=
  ∀ (η : ChainsByDim), (∀ p, Fundamental p (η p)) →
    ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
      {A : Subcomplex X} {B : Subcomplex Y} {x : X} {y : Y}
      [CWStructure (Total x)] [CWStructure (Total y)] (L : Lifted A x) (M : Lifted B y),
      A.carrier = ∅ → B.carrier = ∅ →
      ∀ (b : CellularMap X Y) (l : CellularMap (Total x) (Total y))
        (h : Set.MapsTo l.map L.sub.carrier M.sub.carrier),
      (∀ z, π y (l.map z) = b.map (π x z)) →
      ∀ {p : ℕ} {a : Cell X p} (D : HLayerMap.Disks b.map p a)
        (c : Index L.sub p), Above L c a →
      ∃ d : Fin D.n → Index M.sub p,
        (∀ i, Above M (d i) (D.c i) ∧ ∃ γ : Path (l.map (center L c)) (center M (d i)),
          ∀ r, π y (γ r) = HLayerMap.route D i r) ∧
        layerPush L.sub M.sub l h p (gen L η c) = ∑ i, D.sign i • gen M η (d i)
end Spec
end JointTopology.Homotopy.HSerreLifts
