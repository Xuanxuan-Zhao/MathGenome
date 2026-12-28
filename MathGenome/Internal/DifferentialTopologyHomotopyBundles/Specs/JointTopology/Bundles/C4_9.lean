import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BMarked
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCoverFiber
noncomputable section
universe u
namespace JointTopology.Bundles.C4_9.Spec
open P202.Cellular P202Specs.Topology P202Specs.UniversalCoefficientsCohomology
open Homotopy HUniversal.Spec HPi.Spec C3_6.Spec
open Specs.Geo0702.Core.Principal
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open BCoverClass.Spec HReplacements.Spec HCG HCG.Spec

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

open P202Specs.RelativeFundamentalClass P202Specs.CohomologyPairs HomologicalComplex

/-- Forget the marked point to obtain the ordinary obstruction. -/
abbrev ordinaryClass (a : cohom F.{u} 1 y) : BAxes.Spec.Coh F.{u} 2 Y :=
  homologyMap (relativeToAbsolute ℤ F.{u} (boundaryPair Y {y})) 2 a

def criterion {E G : Type u} [Group E] [Group G] [TopologicalSpace E] [TopologicalSpace G]
    (p : ContinuousMonoidHom E G) (Q : PrincipalBundle G (BG G) (EG G))
    (ε : BAxes.Spec.Coh F.{u} 2 (BG G)) : Prop :=
  ∀ (A D : Type u) [TopologicalSpace A] [CWStructure A] [TopologicalSpace D]
    (B : PrincipalBundle G A D),
    (∃ g : C(A,BG G), Nonempty (PrincipalIso B (pullback Q g g.continuous))) ∧
    ∀ g : C(A,BG G), Nonempty (PrincipalIso B (pullback Q g g.continuous)) →
      (Nonempty (Marked.Lift p.toMonoidHom B) ↔
        ∃ l : C(A,BG E), g.Homotopic ((BG.map p).comp l)) ∧
      (Nonempty (Marked.Lift p.toMonoidHom B) ↔ BAxes.Spec.pull F.{u} 2 g ε = 0)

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
      a ≠ 0 ∧ pull q a = 0 ∧ BCoverFiber.Spec.fiberDiagram h q a ∧
      criterion p Q (ordinaryClass a)

end JointTopology.Bundles.C4_9.Spec
