import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFilteredNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreCoBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreCoPush

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open P202Specs.RelativeSingularChains (Pair)
open JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
namespace JointTopology.Homotopy.HSerreCoConnected
open HSerreCoBasis HAttachBoundary
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def reversePath {X : Type u} [TopologicalSpace X] (L : integral.{v,u} X)
    {x y : X} (p : Path x y) :=
  L.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p.symm))

abbrev absolute (X : TopCat.{u}) : Pair.{u} := ⟨X, ∅⟩
def arrow {X Y : TopCat.{u}} (f : X ⟶ Y) : absolute X ⟶ absolute Y :=
  ⟨f, fun _ h => False.elim h⟩

structure Cellular (r : pairsType.{0,v,u}) (η : Generators) (X : TopCat.{u})
    [CWStructure X] (L : integral.{v,u} X) where
  C : CochainComplex (ModuleCat.{max u v} ℤ) ℕ
  ev : ∀ p, C.X p ≃+ Values L p
  iso : ∀ p, C.homology p ≃+ (cochains r (absolute X) L).homology p
  incidence : ∀ {p n : ℕ} {c : Cell X (p+1)} (N : Normalization c n) (w : Fin n → ℤ),
    Signs N (η (p+1)) (fun _ => η p) w → Lifts N →
    ∀ z, ev (p+1) (C.d p (p+1) z) c =
      ∑ i, w i • reversePath L (route N i) (ev p z (N.c i))

def Cellular.maps {r : pairsType.{0,v,u}} {η : Generators} {X Y : TopCat.{u}}
    [CWStructure X] [CWStructure Y] {L : integral.{v,u} X} {K : integral.{v,u} Y}
    (A : Cellular r η X L) (B : Cellular r η Y K) : Prop :=
  ∀ (f : X ⟶ Y) (b : CellularMap X Y) (J : f.hom.Homotopy b.map)
    (β : pullback f K ⟶ L), ∃ F : B.C ⟶ A.C,
    (∀ p z, A.iso p (homologyMap F p z) =
      homologyMap (contra r (arrow f) β) p (B.iso p z)) ∧
    ∀ (p : ℕ) (c : Cell X p) (d : HLayerMap.Disks b.map p c) z,
      A.ev p (F.f p z) c =
        ((homotopyIso (f := f) (g := TopCat.ofHom b.map) J K).inv ≫ β).app ⟨center p c⟩
          (∑ i, d.sign i • reversePath K (HLayerMap.route d i) (B.ev p z (d.c i)))

def Expected.connected : Prop :=
  ∀ (r : pairsType.{0,v,u}) (η : Generators), (∀ n, HLayer.Fundamental n (η n)) →
    ∃ A : ∀ (X : TopCat.{u}) [CWStructure X] [ConnectedSpace X] (L : integral.{v,u} X),
      Cellular r η X L,
    ∀ (X Y : TopCat.{u}) [CWStructure X] [CWStructure Y] [ConnectedSpace X]
      [ConnectedSpace Y] (L : integral.{v,u} X) (K : integral.{v,u} Y),
      (A X L).maps (A Y K)
end JointTopology.Homotopy.HSerreCoConnected
