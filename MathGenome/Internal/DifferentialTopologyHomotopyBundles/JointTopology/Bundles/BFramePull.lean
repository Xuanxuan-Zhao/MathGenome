import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameOverPart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellApprox
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameTranslate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameUnique
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace JointTopology.Bundles.FrameNatural.Twisted
open Top03Specs.LocalSingular P202Specs.SingularChains P202.Cellular P202Specs.Topology CategoryTheory HomologicalComplex
open P202.Homology.CellLocalization JointTopology.Homotopy HObCo.Spec
open Stages.FirstGroup
open private family emptyPart empty_carrier from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000
universe u

open Loop.Obstruction.Naturality ConeGeometry
variable {X Y Dst : Type u} [TopologicalSpace X] [CWStructure X]
    [TopologicalSpace Y] [CWStructure Y] 
    [TopologicalSpace Dst] [CWStructure Dst] 

    {V : VBundle ℝ X} {m : V.Metric} {j n : ℕ}
open Loop Loop.Obstruction
local notation "rs" => PullGeometry.restrictSystem


open unitInterval
open LocalHomology.Prism

abbrev pt (G : C(I × Y,X)) (t : I) : C(Y,X) :=
  (endpoint (X:=TopCat.of Y) (Y:=TopCat.of X) G t).hom

def along (G : C(I × Y,X)) (L : LocalSystems.integral.{0,u} X) :
    Reduction (rs (pt G 0) L) (rs (pt G 1) L) where
  E y :=
    let A := (LocalSystems.homotopyIso (tracks (X:=TopCat.of Y) (Y:=TopCat.of X) G) L).app ⟨y⟩
    { toFun := A.hom
      invFun := A.inv
      left_inv := fun w => by rw [←ModuleCat.comp_apply,A.hom_inv_id];rfl
      right_inv := fun w => by rw [←ModuleCat.comp_apply,A.inv_hom_id];rfl
      map_add' := map_add A.hom.hom }
  nat {x y} p w := by
    let A := LocalSystems.homotopyIso (tracks (X:=TopCat.of Y) (Y:=TopCat.of X) G) L
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (A.hom.naturality p)) w

omit [CWStructure X] [CWStructure Y] in
lemma slide (G : C(I × Y,X)) (L : LocalSystems.integral.{0,u} X)
    (z : Z L (n+1)) :
    Same (rs (pt G 1) L) ((along G L).co _ (pre (pt G 0) z.val)) (pre (pt G 1) z.val) := by
  let b := 𝟙 (rs (pt G 1) L)
  have h := backward_succ (X:=TopCat.of Y) (Y:=TopCat.of X) (K:=L) G b n z.val
  have hz : LocalSystems.coboundary (X:=TopCat.of X) L _ z.val = 0 := z.property
  rw [hz,map_zero,zero_add] at h
  refine ⟨-(backward (X:=TopCat.of Y) (Y:=TopCat.of X) (K:=L) G b n z.val),?_⟩
  rw [map_neg]

  exact neg_eq_iff_add_eq_zero.mpr (by
    rw [←add_sub_assoc]
    exact sub_eq_zero.mpr h.symm)

abbrev flipG (G : C(I × Y,X)) : C(Y × I,X) := ⟨fun z => G (z.2,z.1), G.continuous.comp continuous_swap⟩
abbrev Travel (V : VBundle ℝ X) (m : V.Metric) (j : ℕ) (G : C(I × Y,X)) :=
  Grid.Transport (flipG G) (inc V m j) (emptyOp _)

variable {G : C(I × Y,X)} (U : Travel V m j G)
def retreat {k : ℕ} (s : Section (pullInc (inc V m j) (pt G 1)) k) :
    Section (pullInc (inc V m j) (pt G 0)) k where
  val t := U.move t.val 1 0 (s.val t)
  cont := continuous_subtype_val.prodMk (U.joint Subtype.val (fun _ => 1) (fun _ => 0)
    s.val continuous_subtype_val continuous_const continuous_const s.cont.snd)

include U in
omit [CWStructure X] [CWStructure Y] in
lemma go {Z : Type} [TopologicalSpace Z] (y : C(Z,Y)) (t r : I) (v : ∀ z, D V m j (G (t,y z)))
    (h : Continuous (fun z => inc V m j _ (v z))) :
    Continuous (fun z => inc V m j _ (U.move (y z) t r (v z))) := by
  let f : ULift.{u} Z ≃ₜ Z := Homeomorph.ulift
  have hs := U.joint (fun z => y (f z)) (fun _ => t) (fun _ => r)
    (fun z => v (f z)) (y.continuous.comp f.continuous) continuous_const continuous_const
    (h.comp f.continuous)
  exact hs.comp f.symm.continuous

def retreatChart {k : ℕ} (d : C(Disk k,Y)) (T : Chart (pullInc (inc V m j) (pt G 1)) d) :
    Chart (pullInc (inc V m j) (pt G 0)) d where
  e z := ((U.move (d z) 1 0).symm.trans (T.e z)).trans (U.move (d (Loop.center _)) 1 0)
  normalized w := by
    let e := U.move (d (Loop.center _)) 1 0
    exact (congrArg e (T.normalized (e.symm w))).trans (e.apply_symm_apply w)
  forward z v h := by
    apply (U.move (d (Loop.center _)) 1 0).continuous.comp
    apply T.forward z
    refine ((d.continuous.comp z.continuous).prodMk ?_)
    simp only [U.reverse]
    exact go U (d.comp z) 0 1 v h.snd
  backward z v := by
    refine (d.continuous.comp z.continuous).prodMk ?_
    have e := T.backward z ((asHomeoMap (U.move (d (Loop.center _)) 1 0).symm).comp v)
    exact go U (d.comp z) 1 0 (fun w => (T.e (z w)).symm
      ((U.move (d (Loop.center _)) 1 0).symm (v w))) e.snd


open HObChange.Spec (Orientation)
include U in
omit [CWStructure X] [CWStructure Y] in
lemma carry_sphere (R : Higher V m j n) (y : Y)
    (Q : Orientation (n+2)) (b : C(Sphere (n+3),D V m j (G (1,y))))
    (c : C(Sphere (n+3),D V m j (G (0,y))))
    (hc : ∀ z, U.move y 1 0 (b z) = c z) :
    (along G R.L).E y (R.e _ _ (onSphere Q c)).toAdd = (R.e _ _ (onSphere Q b)).toAdd := by
  let p : C(I,X) := ⟨fun t => G (t,y),by fun_prop⟩
  let d (t : I) := (asHomeoMap (U.move y 1 t)).comp b
  let v (t : I) : CubeMap (n+2) (d t Q.pole) :=
    cubeMap (⟨d t,rfl⟩ : PointedMap _ _ Q.pole (d t Q.pole))
      (⟨Q.q,fun u h => (Q.boundary u).mpr h⟩ : CubeMap (n+2) Q.pole)
  have h : Continuous (fun z : I × UnitCube (n+2) => inc V m j _ (v z.1 z.2)) := by
    let F := ULift.{u} (I × UnitCube (n+2))
    let f : F ≃ₜ I × UnitCube (n+2) := Homeomorph.ulift
    have ht := U.joint (fun _ : F => y) (fun _ => 1) (fun z => (f z).1)
      (fun z => b (Q.q (f z).2)) continuous_const continuous_const f.continuous.fst
      ((frame_continuous V m (j+1) _).comp (b.continuous.comp (Q.q.continuous.comp f.continuous.snd)))
    exact ht.comp f.symm.continuous
  have hm := R.move p (fun t => d t Q.pole) v h
  have eq0 : d 0 = c := ContinuousMap.ext hc
  have eq1 : d 1 = b := ContinuousMap.ext fun z => U.same y 1 (b z)
  have eq (t : I) (e : C(Sphere (n+3), D V m j (G (t,y)))) (he : d t = e) :
      (R.e _ _ (cubeClass (v t))).toAdd = (R.e _ _ (onSphere Q e)).toAdd := by
    subst e
    rfl
  exact (congrArg ((along G R.L).E y) (eq 0 c eq0).symm).trans (hm.trans (eq 1 b eq1))

include U in
omit [CWStructure X] in
lemma carry_rim (R : Higher V m j n) (s : Section (pullInc (inc V m j) (pt G 1)) (n+2))
    (c : Cell Y (n+3)) (T : Chart (pullInc (inc V m j) (pt G 1)) (characteristic Y (n+3) c))
    (Q : Orientation (n+2)) :
    (along G R.L).E _ (R.e _ _ (onSphere Q (PullGeometry.pulledRim V m (pt G 0)
      (retreat U s) c (retreatChart U _ T)))).toAdd =
    (R.e _ _ (onSphere Q (PullGeometry.pulledRim V m (pt G 1) s c T))).toAdd := by
  apply carry_sphere U R (characteristic Y _ c (Loop.center _)) Q
  intro z
  let u := boundaryInclusion _ z
  let e := U.move (characteristic Y _ c u) 1 0
  let w := s.val (attachingMap _ c z)
  exact congrArg (fun t => U.move (characteristic Y _ c (Loop.center _)) 1 0 (T.e u t))
    (e.symm_apply_apply w).symm

omit [CWStructure X] in
lemma carry_values (A : Travel V m j G) (R : Higher V m j n) (z : Z R.L (n+3))
    (h : PullGeometry.PullValues V m (pt G 0) R z) :
    PullGeometry.PullValues V m (pt G 1) R z := by
  intro s
  obtain ⟨v,hv,h0,he⟩ := h (retreat A s)
  let F := along G R.L
  refine ⟨F.cyc v,same_chain (reduction_same F hv) (slide G R.L z),?_,?_⟩
  · intro t ht
    exact (congrArg (F.E _) (h0 t ht)).trans (map_zero _)
  intro c T Q
  change read (F.co _ v.val) _ _ = _
  rw [Reduction.eval]
  change (along G R.L).E _ (read v.val _ _) = _
  rw [he c (retreatChart A _ T) Q]
  exact carry_rim A R s c T Q

lemma by_approximation (R : Higher V m j n) (hr : V.rank = j+(n+3)) (z : Z R.L (n+3))
    (hz : Realizes R z) (f : C(Y,X)) : PullGeometry.PullValues V m f R z := by
  let := CWParacompact.base X
  obtain ⟨g,hg,⟨H⟩⟩ := relativeCellularApproximation (emptyPart Y) f
    (by intro n; rw [empty_carrier,Set.empty_inter]; exact Set.mapsTo_empty _ _)
  let b : CellularMap Y X := ⟨g,by
    intro i
    cases i with
    | zero => rw [P202.Topology.HomotopyExtension.skeletonLT_zero]; exact Set.mapsTo_empty _ _
    | succ k =>
      rw [←P202.Topology.skeletonIndexing,←P202.Topology.skeletonIndexing]
      exact hg k⟩
  let F := H.toHomotopy.symm
  let K := F.toContinuousMap
  have h₀ : pt K 0 = b.map := ContinuousMap.ext F.map_zero_left
  have h₁ : pt K 1 = f := ContinuousMap.ext F.map_one_left
  obtain ⟨A⟩ := family V m j (flipG K)
  rw [←h₁]
  apply carry_values (G:=K) A
  rw [h₀]
  exact cellular b R hr z hz

end JointTopology.Bundles.FrameNatural.Twisted

namespace JointTopology.Bundles.FrameNatural.PullGeometry

theorem pullback : pullType.{u} := by
  intro X _ _ V m j n hr R z hz Y _ _ f
  exact Twisted.by_approximation R hr z hz f

end JointTopology.Bundles.FrameNatural.PullGeometry
end
