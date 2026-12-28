import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BAxes
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BHigherCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HWeakLift

noncomputable section
universe u
namespace JointTopology.Bundles.BCoverClass.Spec
open P202.Cellular P202Specs.Topology P202Specs.UniversalCoefficientsCohomology
open Homotopy HUniversal.Spec HPi.Spec C3_6.Spec
open Specs.Geo0702.Core.Principal
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev F := ULift.{u} (ZMod 2)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- In positive degree use reduced cohomology relative to the marked point,
as in TOP04-3.6. The normalized Hurewicz map factors through ordinary H₂. -/
abbrev value (h : Hure.{u}) [PathConnectedSpace X] (x : X)
    (a : cohom F.{u} 1 x) (t : positivePi 1 X x) :=
  evaluation ℤ F.{u} (red x) 2 a (h 1 X x t)

def natural (h : Hure.{u}) : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (x : X) (y : Y)
    (k : PointedMap X Y x y) (a : cohom F.{u} 1 y) (t : positivePi 1 X x),
    value h x (pull k a) t = value h y a (induced 1 k t)

def diagram (h : Hure.{u}) (p : PointedMap X Y x y) (a : cohom F.{u} 1 y) : Prop :=
  ∃ (W V : Type u) (_ : TopologicalSpace W) (_ : TopologicalSpace V)
    (_ : CWStructure W) (_ : CWStructure V) (w : W) (v : V)
    (i : PointedMap W X w x) (j : PointedMap V Y v y) (k : PointedMap W V w v),
    w ∈ skeleton W 0 ∧ v ∈ skeleton V 0 ∧ weakEquivalence i.map ∧ weakEquivalence j.map ∧
    (p.map.comp i.map).HomotopicRel (j.map.comp k.map) {w} ∧
    ∃ (T : Type u) (_ : TopologicalSpace T) (_ : CWStructure T)
      (M : Model F.{u} 1 T) (b : cohom F.{u} 1 M.point) (f : PointedMap V T v M.point),
      realizes h M b ∧ represents b ∧ pull f b = pull j a ∧
      (f.map.comp k.map).HomotopicRel (ContinuousMap.const W M.point) {w}

variable {E G : Type u} [Group E] [Group G] [TopologicalSpace E] [TopologicalSpace G]

abbrev pointed (p : ContinuousMonoidHom E G) : PointedMap E G 1 1 :=
  ⟨⟨p,p.continuous⟩,map_one p⟩

def result : Prop :=
  ∀ {m n : ℕ} (E G : Type u) [Group E] [Group G] [TopologicalSpace E] [TopologicalSpace G]
    [ConnectedSpace E] [ConnectedSpace G] (S : Manifold m .euclidean E)
    (R : Manifold n .euclidean G), LieStructure S → LieStructure R →
    ∀ p : ContinuousMonoidHom E G, Covering p → Nat.card (Fiber p 1) = 2 →
    ∀ e : EG E,
    ∃ (P : PrincipalBundle E (BG E) (EG E)) (Q : PrincipalBundle G (BG G) (EG G))
      (D : BFibration.Boundary P e) (L : BFibration.Boundary Q (EG.map p e))
      (q : PointedMap (BG E) (BG G) (P.proj e) (Q.proj (EG.map p e)))
      (χ : Pi1 G 1 →* Multiplicative (ZMod 2)) (h : Hure.{u})
      (_ : PathConnectedSpace (BG E)) (_ : PathConnectedSpace (BG G))
      (a : cohom F.{u} 1 (Q.proj (EG.map p e))),
      P.proj = EG.proj ∧ P.action = EG.action E ∧ Q.proj = EG.proj ∧ Q.action = EG.action G ∧
      q.map = BG.map p ∧ BAxes.Spec.TrivialLoops (BG E) ∧ BAxes.Spec.TrivialLoops (BG G) ∧
      (∀ n, Function.Bijective (D.high n) ∧ Function.Bijective (L.high n) ∧
        ∀ t, L.high n (induced (n+1) q t) = induced n (pointed p) (D.high n t)) ∧
      Function.Surjective χ ∧ χ.ker = (pointed p).induced.range ∧
      normalized h ∧ natural h ∧
      (∀ t, value h _ a t = ULift.up (χ (oneEquiv (1 : G) (L.high 0 t))).toAdd) ∧
      a ≠ 0 ∧ pull q a = 0 ∧ diagram h q a

end JointTopology.Bundles.BCoverClass.Spec
