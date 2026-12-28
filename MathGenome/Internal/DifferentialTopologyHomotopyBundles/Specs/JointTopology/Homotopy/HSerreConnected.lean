import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreH
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreLifts

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex P202.Cellular
open JointTopology.LocalSystems JointTopology.LocalHomology
universe u v
namespace JointTopology.Homotopy.HSerreConnected
open HSerreH HLayer HAttachBoundary HSerreLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev point {B : TopCat.{u}} [CWStructure B] {p : ℕ} (a : Cell B p) :=
  characteristic B p a (origin p)

abbrev along {B : TopCat.{u}} (L : integral.{max u v,u} B) {x y : B} (γ : Path x y) :=
  L.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ))

variable (r : Rules.{u,v}) (η : ChainsByDim)
structure SignedModel (B : TopCat.{u}) [CWStructure B] (L : integral.{max u v,u} B) where
  W : ChainComplex (ModuleCat.{max u v} ℤ) ℕ
  ι : ∀ p (a : Cell B p), L.obj ⟨point a⟩ ⟶ W.X p
  coproduct : ∀ p, IsIso (Sigma.desc (ι p))
  iso : ∀ p, W.homology p ≅ (chains r (emptyPair B) L).homology p
  boundary : ∀ {p n : ℕ} {a : Cell B (p+1)} (N : Normalization a n)
    (w : Fin n → ℤ), Signs N (η _) (fun _ => η p) w → Lifts N →
    ∀ m, W.d (p+1) p (ι _ a m) = ∑ i, w i • ι p (N.c i) (along L (route N i) m)

variable {r η}
def SignedMap {B Y : TopCat.{u}} [CWStructure B] [CWStructure Y]
    {L : integral.{max u v,u} B} {K : integral.{max u v,u} Y}
    (S : SignedModel r η B L) (T : SignedModel r η Y K)
    (b : C(B,Y)) (c : CellularMap B Y) (J : b.Homotopy c.map)
    (α : L ⟶ pullback (TopCat.ofHom b) K) : Prop :=
  ∃ g : S.W ⟶ T.W,
    (∀ {p : ℕ} {a : Cell B p} (D : HLayerMap.Disks c.map p a) m,
      g.f p (S.ι p a m) = ∑ i, D.sign i • T.ι p (D.c i)
        (along K (HLayerMap.route D i) (along K (J.evalAt (point a)) (α.app ⟨point a⟩ m)))) ∧
    ∀ p, homologyMap g p = HFilteredNatural.pushH r p (S.iso p) (T.iso p)
      (baseMap (B := B) (Y := Y) b) α

def Spec.connectedModels : Prop :=
  ∀ (r : Rules.{u,v}) (η : ChainsByDim), (∀ p, Fundamental p (η p)) →
  ∃ S : ∀ (B : TopCat.{u}) [CWStructure B] [ConnectedSpace B]
    (L : integral.{max u v,u} B), SignedModel r η B L,
  ∀ (B Y : TopCat.{u}) [CWStructure B] [CWStructure Y] [ConnectedSpace B] [ConnectedSpace Y]
    (L : integral.{max u v,u} B) (K : integral.{max u v,u} Y)
    (b : C(B,Y)) (c : CellularMap B Y) (J : b.Homotopy c.map)
    (α : L ⟶ pullback (TopCat.ofHom b) K), SignedMap (S B L) (S Y K) b c J α
end JointTopology.Homotopy.HSerreConnected
