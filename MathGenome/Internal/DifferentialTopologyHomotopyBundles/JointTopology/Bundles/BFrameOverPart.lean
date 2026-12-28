import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFramePairedLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameTranslate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameUnique
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace JointTopology.Bundles.FrameNatural.Twisted
open Top03Specs.LocalSingular P202Specs.SingularChains P202.Cellular P202Specs.Topology CategoryTheory HomologicalComplex
open P202.Homology.CellLocalization JointTopology.Homotopy HObCo.Spec
open Stages.FirstGroup
open private higher_charts from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 310000
universe u

open Loop.Obstruction.Naturality ConeGeometry
variable {X Y Dst : Type u} [TopologicalSpace X] [CWStructure X]
    [TopologicalSpace Y] [CWStructure Y] 
    [TopologicalSpace Dst] [CWStructure Dst] 

    {V : VBundle ℝ X} {m : V.Metric} {j n : ℕ}
open Loop Loop.Obstruction
local notation "rs" => PullGeometry.restrictSystem


open Components
attribute [local instance] Components.cw Components.conn
omit [CWStructure X] [CWStructure Y] in
lemma same_pre {L : LocalSystems.integral.{0,u} X} {z v : Co L (n+1)} (f : C(Y,X))
    (h : Same L v z) : Same (rs f L) (pre f v) (pre f z) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨pre f u,?_⟩
  rw [←pre_d,hu]
  rfl

omit [CWStructure X] in
lemma same_chain {L : LocalSystems.integral.{0,u} X} {z v w : Co L (n+1)}
    (h : Same L z v) (k : Same L v w) : Same L z w := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨t,ht⟩ := k
  exact ⟨u+t, by rw [map_add,hu,ht,sub_add_sub_cancel]⟩

omit [CWStructure X] [CWStructure Y] [CWStructure Dst] in
def composeRes (L : LocalSystems.integral.{0,u} X) (b : C(Y,X)) (g : C(Dst,Y)) :
    Reduction (rs g (rs b L)) (rs (b.comp g) L) where
  E _ := AddEquiv.refl _
  nat := by
    rintro ⟨x⟩ ⟨y⟩ p w
    change PathClass x y at p
    induction p using Path.Homotopic.Quotient.ind
    rfl

omit [CWStructure X] [CWStructure Y] in
def cycleRes {L : LocalSystems.integral.{0,u} X} (f : C(Y,X)) (z : Z L n) : Z (rs f L) n :=
  ⟨pre f z.val,by
    change δ (pulled L f) n (pre f z.val) = 0
    rw [← pre_d,show δ L n z.val = 0 from z.property]
    rfl⟩

lemma match_orig (R : Higher V m j n) (hr : V.rank = j+(n+3)) (z : Z R.L (n+3))
    (hz : Realizes R z) (i : Components.Part X)
    (s : Section (inc V m j) (n+2)) (v : Z (rs (inside i).map R.L) (n+3))
    (hv : Matches R (inside i).map (partialOn s i) v) :
    Same _ v.val (pre (inside i).map z.val) := by
  obtain ⟨_,⟨Q⟩,h⟩ := hz
  obtain ⟨w,hw,h0,hc⟩ := h s
  have ha : Same _ v.val v.val := ⟨0,by rw [map_zero,sub_self]⟩
  have hb : Same _ (cycleRes (inside i).map w).val (pre (inside i).map z.val) :=
    same_pre (inside i).map hw
  refine same_local Q ha hb hv.1 ?_ ?_
  · intro t ht
    apply h0
    intro u
    exact (inside i).skeletal _ (ht u)
  intro c
  obtain ⟨T⟩ := higher_charts V m stiefel Loop.frames hr _ (characteristic X (n+3) c.val)
  rw [hv.2 c (chartOn i c T) Q]
  exact (hc c.val T Q).symm

lemma on_part [ConnectedSpace Y] (R : Higher V m j n) (hr : V.rank = j+(n+3)) (z : Z R.L (n+3))
    (hz : Realizes R z) (i : Components.Part X) (g : CellularMap Y (part i))
    (q : Section (pullInc (inc V m j) (joinCells (inside i) g).map) (n+2)) :
    ∃ w : Z (rs (joinCells (inside i) g).map R.L) (n+3),
      Same _ w.val (pre (joinCells (inside i) g).map z.val) ∧ Matches R (joinCells (inside i) g).map q w := by
  let := CWParacompact.base X
  obtain ⟨L⟩ := coefficientSystem V m stiefel hr
  let a (x : X) := ((fiberBase V m j (n+1) hr).1 x).2.1.some
  obtain ⟨s⟩ := hz.1
  obtain ⟨v,w,hv,hw,e⟩ := paired_small L a R (inside i) g hr (partialOn s i) q
  have h := match_orig R hr z hz i s v hv
  have t := reduction_same (composeRes R.L (inside i).map g.map) (same_pre g.map h)
  exact ⟨w,same_chain e t,hw⟩

lemma over_connected [ConnectedSpace Y] (R : Higher V m j n) (hr : V.rank = j+(n+3))
    (z : Z R.L (n+3)) (hz : Realizes R z) (f : CellularMap Y X)
    (q : Section (pullInc (inc V m j) f.map) (n+2)) :
    ∃ w : Z (rs f.map R.L) (n+3), Same _ w.val (pre f.map z.val) ∧ Matches R f.map q w := by
  let y : Y := Classical.arbitrary _
  let i := tag (f.map y)
  let b : C(Y,part i) := ⟨fun t => ⟨f.map t,Components.mem.mpr (Components.same f.map t y)⟩,
    f.map.continuous.subtype_mk _⟩
  let g : CellularMap Y (part i) := ⟨b,fun k t ht => by
    rw [Components.skeleton];exact f.skeletal k ht⟩
  exact on_part R hr z hz i g q


variable (f : CellularMap Y X)

def qOn (s : Section (pullInc (inc V m j) f.map) n) (i : Components.Part Y) :
    Section (pullInc (inc V m j) (joinCells f (inside i)).map) n := by
  let u : skeletonLT (part i) (n+1) → skeletonLT Y (n+1) := fun z =>
    ⟨z.val.val,(inside i).skeletal _ z.property⟩
  have hu : Continuous u := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact ⟨fun z => s.val (u z),continuous_subtype_val.prodMk (s.cont.comp hu).snd⟩

def chartOver (i : Components.Part Y) (c : Cell (part i) n)
    (T : Chart (pullInc (inc V m j) f.map) (characteristic Y n c.val)) :
    Chart (pullInc (inc V m j) (joinCells f (inside i)).map) (characteristic (part i) n c) where
  e := T.e
  normalized := T.normalized
  forward z v h := T.forward z v (continuous_subtype_val.comp h.fst |>.prodMk h.snd)
  backward z v := ((characteristic (part i) n c).continuous.comp z.continuous).prodMk
    (T.backward z v).snd

lemma cellular (R : Higher V m j n) (hr : V.rank = j+(n+3))
    (z : Z R.L (n+3)) (hz : Realizes R z) : PullGeometry.PullValues V m f.map R z := by
  intro s
  choose w hw hm using fun i => over_connected R hr z hz (joinCells f (inside i)) (qOn f s i)
  let bridge (i : Components.Part Y) : Reduction (rs (joinCells f (inside i)).map R.L)
        (Components.coeff (rs f.map R.L) i) := by
    refine ⟨fun _ => AddEquiv.refl _,?_⟩
    rintro ⟨x⟩ ⟨y⟩ p a
    change PathClass x y at p
    induction p using Path.Homotopic.Quotient.ind
    rfl
  obtain ⟨v,hv⟩ := glue_cycles (L:=rs f.map R.L) (fun i => (bridge i).cyc (w i))
  refine ⟨v,glue_same ?_,glue_vanish ?_,?_⟩
  · intro i
    rw [hv]
    exact reduction_same (bridge i) (hw i)
  · intro i
    rw [hv]
    intro t ht
    exact (congrArg ((bridge i).E _) ((hm i).1 t ht)).trans (map_zero _)
  intro c T Q
  let i := tag (characteristic Y _ c (Loop.center _))
  let d : Cell (part i) (n+3) := ⟨c,rfl⟩
  have h := (hm i).2 d (chartOver f i d T) Q
  have he := congrArg (fun b => read b (characteristic (part i) _ d) Q.q) (hv i)
  exact he.trans h
end JointTopology.Bundles.FrameNatural.Twisted
end
