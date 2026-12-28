import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CellComparison

noncomputable section
open P202Specs.CellularDegrees
open CategoryTheory CategoryTheory.Limits P202.Cellular P202Specs.Topology SubgroupCover
open P202Specs.RelativeSingularChains P202Specs.CellularChains
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
universe u
namespace JointTopology.Homotopy.HCellularCover
open HCover.Spec
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {A : Subcomplex X} {B : Subcomplex Y} {x : X} {y : Y}

abbrev π (x : X) : Total x → X := endpoint ⊥

structure Lifted (A : Subcomplex X) (x : X) [CWStructure (Total x)] where
  sub : Subcomplex (Total x)
  full : sub.carrier = π x ⁻¹' A.carrier
  sk : ∀ n, skeletonLT (Total x) n = π x ⁻¹' skeletonLT X n
  act : Action (Pi1 X x) sub
  deck : ∀ g z, (act.act g).map z = prepend g z
  label : ∀ n, (Index A n × Pi1 X x) ≃ Index sub n
  projects : ∀ n i g t, π x (characteristic (Total x) n (label n (i,g)).val t) =
    characteristic X n i.val t
  translate : ∀ n i g h, act.perm n g (label n (i,h)) = label n (i,g*h)

abbrev Orientation (n : ℕ) :=
  ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ (referenceDiskPair.{u} n) (n : ℤ)

namespace Expected
def existsLifted : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    (A : Subcomplex X) (x : X), ∃ _ : CWStructure (Total x), Nonempty (Lifted A x)

variable [CWStructure (Total x)] [CWStructure (Total y)]

def comparison : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X}
    {x : X} [CWStructure (Total x)] (L : Lifted A x),
    Nonempty (Comparison L.act) ∧
    (∀ n q : ℕ, q ≠ n → IsZero (relativeHomology ℤ ℤ (layer L.sub n) (q : ℤ))) ∧
    (∀ n, Nonempty (Orientation.{u} n)) ∧
    ∀ o : ∀ n, Orientation.{u} n,
    ∃ b : ∀ n, Module.Basis (Index L.sub n) ℤ (group L.sub ℤ ℤ n),
      (∀ n c, b n c = (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
        (diskMap L.sub n c) (o n 1)) ∧
      (∀ n i g h, leftC L.act g n (b n (L.label n (i,h))) =
        b n (L.label n (i,g*h))) ∧
      ∀ n, ∃ e : chainGroup (Total x) ℤ ℤ n ≃ₗ[ℤ] (Cell (Total x) n →₀ ℤ),
        (∀ c m, e (cellClass (Total x) ℤ ℤ n c (o n m)) = Finsupp.single c m) ∧
        ∀ (c : Index L.sub (n+1)) (d : Index L.sub n),
          (b n).repr (boundary L.sub ℤ ℤ n (b (n+1) c)) d =
          e (differential (Total x) ℤ ℤ n
            (cellClass (Total x) ℤ ℤ (n+1) c.val (o (n+1) 1))) d.val

def Intertwines (l : C(Total x, Total y)) (φ : Pi1 X x →* Pi1 Y y) :=
  ∀ g z, l (prepend g z) = prepend (φ g) (l z)

def naturality : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    {A : Subcomplex X} {B : Subcomplex Y} {x : X} {y : Y}
    [CWStructure (Total x)] [CWStructure (Total y)]
    (L : Lifted A x) (M : Lifted B y) (p : Comparison L.act) (q : Comparison M.act)
    (f : CellularMap X Y), Set.MapsTo f.map A.carrier B.carrier →
    (∃ l : C(Total x, Total y), ∀ z, π y (l z) = f.map (π x z)) ∧
    ∀ l : C(Total x, Total y), (∀ z, π y (l z) = f.map (π x z)) →
    ∃ φ : Pi1 X x →* Pi1 Y y, Intertwines l φ ∧
      (∀ k : C(Total x, Total y), (∀ z, π y (k z) = f.map (π x z)) →
        ∃! h : Pi1 Y y, (∀ z, k z = prepend h (l z)) ∧
          Intertwines k ((MulAut.conj h).toMonoidHom.comp φ)) ∧
      ∃ (a : CellularMap (Total x) (Total y)) (_ : a.map = l)
        (ha : Set.MapsTo a.map L.sub.carrier M.sub.carrier)
        (F : CCell L.sub ⟶ CCell M.sub), (∀ n, F.f n = layerPush L.sub M.sub a ha n) ∧
        ∃ K : _root_.Homotopy (p.e.hom ≫ push L.sub M.sub a ha) (F ≫ q.e.hom),
          ∀ g i j, leftC L.act g i ≫ K.hom i j = K.hom i j ≫ (leftS M.act (φ g)).f j
end Expected
end JointTopology.Homotopy.HCellularCover
