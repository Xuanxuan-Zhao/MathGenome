import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CellChains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFreeCone

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202.Cellular P202Specs.RelativeSingularChains P202Specs.CellularChains
open P202Specs.SingularChains JointTopology.CellQuotients JointTopology.CellChains
open P202Specs.RelativeFundamentalClass.Triple
universe u v w
namespace JointTopology.CellComparison
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {G : Type u} {H : Type v} [Group G] [Group H]

structure Action (G : Type u) [Group G] (A : Subcomplex X) where
  act : G → CellularMap X X
  one : ∀ x, (act 1).map x = x
  mul : ∀ g h x, (act (g*h)).map x = (act g).map ((act h).map x)
  stable : ∀ g, Set.MapsTo (act g).map A.carrier A.carrier
  perm : ∀ n, G → Equiv.Perm (Index A n)
  transport : ∀ n g c t, (act g).map (characteristic X n c.val t) =
    characteristic X n (perm n g c).val t
  free : ∀ n g c, perm n g c = c → g = 1

variable (A : Subcomplex X) (B : Subcomplex Y)
abbrev CCell := CellChains.complex A ℤ ℤ
abbrev Sing := nonnegative ℤ ℤ (total A)
abbrev push (f : CellularMap X Y) (h : Set.MapsTo f.map A.carrier B.carrier) :=
  (relativeFunctor (chainFunctor ℤ ℤ)).map (onTotal A B f h)
abbrev layerPush (f : CellularMap X Y) (h : Set.MapsTo f.map A.carrier B.carrier) (n : ℕ) :=
  (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (onLayer A B f h n)

variable {A B} (a : Action G A) (b : Action H B)
abbrev leftC (g : G) := layerPush A A (a.act g) (a.stable g)
abbrev leftS (g : G) := push A A (a.act g) (a.stable g)

/-- A lift to stage n+1 whose image in the consecutive quotient is a cycle
representing the input class, with the identity normalization on disk classes. -/
def Filtered (f : CCell A ⟶ Sing A) : Prop :=
  ∀ n : ℕ, ∃ t : group A ℤ ℤ n ⟶ (ordinary ℤ ℤ (stagePair A (n+1))).X (n : ℤ),
    f.f n = t ≫ ((relativeFunctor (ordinaryFunctor ℤ ℤ)).map (toUnion A (n+1))).f (n : ℤ) ≫
      (ordinaryDegreeIso ℤ ℤ (total A) n).hom ∧
    ∃ z : group A ℤ ℤ n ⟶ (ordinary ℤ ℤ (layer A n)).cycles (n : ℤ),
      t ≫ ((relativeFunctor (ordinaryFunctor ℤ ℤ)).map
        (tripleProjection (show (stagePair A (n+1)).subspace ⊆ (layer A n).subspace from
          fun _ hx => Or.inl hx))).f (n : ℤ) =
        z ≫ (ordinary ℤ ℤ (layer A n)).iCycles (n : ℤ) ∧
      z ≫ (ordinary ℤ ℤ (layer A n)).homologyπ (n : ℤ) = 𝟙 _

/-- Integral linear maps commuting with every group element are the maps
of left group-ring modules. Impose this also on both homotopies. -/
structure Comparison (a : Action G A) where
  e : HomotopyEquiv (CCell A) (Sing A)
  filtered : Filtered e.hom
  forward : ∀ g n, leftC a g n ≫ e.hom.f n = e.hom.f n ≫ (leftS a g).f n
  backward : ∀ g n, (leftS a g).f n ≫ e.inv.f n = e.inv.f n ≫ leftC a g n
  cells : ∀ g i j, leftC a g i ≫ e.homotopyHomInvId.hom i j =
    e.homotopyHomInvId.hom i j ≫ leftC a g j
  singular : ∀ g i j, (leftS a g).f i ≫ e.homotopyInvHomId.hom i j =
    e.homotopyInvHomId.hom i j ≫ (leftS a g).f j

namespace Expected
def existsComparison : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X}
    {G : Type u} [Group G] (a : Action G A), Nonempty (Comparison a) ∧
    ∀ n q : ℕ, q ≠ n → IsZero (relativeHomology ℤ ℤ (layer A n) (q : ℤ))

def naturality : Prop :=
  ∀ {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] {A : Subcomplex X} {B : Subcomplex Y}
    {G : Type u} {H : Type v} [Group G] [Group H] (a : Action G A) (b : Action H B)
    (p : Comparison a) (q : Comparison b) (φ : G →* H) (f : CellularMap X Y)
    (h : Set.MapsTo f.map A.carrier B.carrier),
    (∀ g x, f.map ((a.act g).map x) = (b.act (φ g)).map (f.map x)) →
    ∃ F : CCell A ⟶ CCell B, (∀ n, F.f n = layerPush A B f h n) ∧
    ∃ K : Homotopy (p.e.hom ≫ push A B f h) (F ≫ q.e.hom),
      ∀ g i j, leftC a g i ≫ K.hom i j = K.hom i j ≫ (leftS b (φ g)).f j

def simplexFree : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X}
    {G : Type u} [Group G] (a : Action G A) (n : ℕ) (s : C(StandardSimplex n, X)),
    (∃ t, s t ∉ A.carrier) → ∀ g, (∀ t, (a.act g).map (s t) = s t) → g = 1
end Expected
end JointTopology.CellComparison
