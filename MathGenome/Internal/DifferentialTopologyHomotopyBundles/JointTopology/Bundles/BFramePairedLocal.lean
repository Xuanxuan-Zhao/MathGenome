import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFramePaired
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameTranslate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameUnique
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace JointTopology.Bundles.FrameNatural.Twisted
open Top03Specs.LocalSingular P202Specs.SingularChains P202.Cellular P202Specs.Topology CategoryTheory HomologicalComplex
open P202.Homology.CellLocalization JointTopology.Homotopy HObCo.Spec
open C3_10.Spec HCellularCover Stages.FirstGroup
open private connectivity emptyPart empty_carrier from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
universe u

open Loop.Obstruction.Naturality ConeGeometry
variable {X Y Dst : Type u} [TopologicalSpace X] [CWStructure X]
    [TopologicalSpace Y] [CWStructure Y] 
    [TopologicalSpace Dst] [CWStructure Dst] 

    {V : VBundle ℝ X} {m : V.Metric} {j n : ℕ}
open Loop Loop.Obstruction
local notation "rs" => PullGeometry.restrictSystem

def Matches (P : Higher V m j n) (f : C(Y,X)) (s : Section (pullInc (inc V m j) f) (n+2))
    (w : Z (rs f P.L) (n+3)) : Prop :=
  Vanishes w.val ∧ ∀ (c : Cell Y (n+3)) (T : Chart (pullInc (inc V m j) f) (characteristic Y (n+3) c))
    (Q : HObChange.Spec.Orientation (n+2)), read w.val (characteristic Y _ c) Q.q =
    (P.e _ _ (onSphere Q (PullGeometry.pulledRim V m f s c T))).toAdd

omit [CWStructure Y] in
lemma reduction_same {L N : LocalSystems.integral.{0,u} Y} (H : Reduction L N)
    {v w : Co L (n+1)} (h : Same L v w) :
    Same N (H.co _ v) (H.co _ w) := by
  obtain ⟨t,ht⟩ := h
  change LocalSystems.coboundary (X:=TopCat.of Y) L n t = v - w at ht
  exact ⟨H.co _ t,(H.cob t).trans (by rw [ht,map_sub])⟩

variable [ParacompactSpace X] (L : TransportSystem V m j n) (a : ∀ x, D V m j x)

def small (b : CellularMap Y X)
    (v : BigCo (induced L b) (upPoints a b) (n+3))
    (h : IsClosedCo (L:=induced L b) (a:=upPoints a b) v) :
    Z (rs b.map (localSystem L a)) (n+3) :=
  ⟨(shrink L a b).co _ v,co_closed L a b v h⟩

lemma small_match (b : CellularMap Y X) (s : Section (pullInc (inc V m j) b.map) (n+2))
    (v : BigCo (induced L b) (upPoints a b) (n+3)) (h : Valid V m b.map (induced L b) (upPoints a b) s v) :
    Matches (higher L a) b.map s (small L a b v h.1) := by
  refine ⟨?_,co_eval L a b s v h⟩
  intro t ht
  exact (congrArg ((shrink L a b).E _) (h.2.1 t ht)).trans (map_zero _)

omit [ParacompactSpace X] in
lemma move_match (P R : Higher V m j n) (hr : V.rank = j+(n+3)) (b : CellularMap Y X)
    (s : Section (pullInc (inc V m j) b.map) (n+2))
    (z : Z (rs b.map P.L) (n+3)) (h : Matches P b.map s z) :
    Matches R b.map s ((overMap b.map (changing P R hr a)).cyc z) := by
  refine ⟨?_,?_⟩
  · intro t ht
    exact (congrArg ((overMap b.map (changing P R hr a)).E _) (h.1 t ht)).trans (map_zero _)
  intro c T Q
  exact eval_change P R hr a b.map (characteristic Y _ c) Q.q _ _ (h.2 c T Q)

include L a in
lemma paired_small [ConnectedSpace Y] [ConnectedSpace Dst]
    (R : Higher V m j n) (b : CellularMap Y X) (g : CellularMap Dst Y) (hr : V.rank = j+(n+3))
    (s : Section (pullInc (inc V m j) b.map) (n+2))
    (q : Section (pullInc (inc V m j) (joinCells b g).map) (n+2)) :
    ∃ v : Z (rs b.map R.L) (n+3), ∃ w : Z (rs (joinCells b g).map R.L) (n+3),
      Matches R b.map s v ∧ Matches R (joinCells b g).map q w ∧
      Same _ w.val (fun t => v.val (postcompose (TopCat.ofHom g.map) t)) := by
  obtain ⟨v,w,hv,hw,h⟩ := paired V m b.map (induced L b) (upPoints a b) g hr s q
  rw [induced_join] at hw
  change BigSame (induced (induced L b) g) (basePts (upPoints a b) g) w
    (fun t => v (postcompose (TopCat.ofHom g.map) t)) at h
  rw [induced_join] at h
  let c := joinCells b g
  let P := higher L a
  let H := changing P R hr a
  let v' := small L a b v hv.1
  let w' := small L a c w hw.1
  refine ⟨(overMap b.map H).cyc v',(overMap c.map H).cyc w',move_match a P R hr b s v'
    (small_match L a b s v hv),move_match a P R hr c q w' (small_match L a c q w hw),?_⟩
  exact reduction_same (overMap c.map H) (co_same L a c w _ h)
end JointTopology.Bundles.FrameNatural.Twisted
end
