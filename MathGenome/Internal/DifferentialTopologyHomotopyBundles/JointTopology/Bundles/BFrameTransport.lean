import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameAbsolute
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace JointTopology.Bundles.FrameNatural.Twisted
open P202.Cellular P202Specs.Topology CategoryTheory P202Specs.SingularChains
open Loop Loop.Obstruction Naturality JointTopology.Homotopy HObCo.Spec HSphereConn.Spec
open HCG HCGMaps Stages.FirstGroup Top03Specs.LocalSingular
open private move smallMap orient from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u v
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {j n : ℕ}

structure Reduction (L : LocalSystems.integral.{v,u} Y) (N : LocalSystems.integral.{0,u} Y) where
  E : ∀ x, L.obj ⟨x⟩ ≃+ N.obj ⟨x⟩
  nat : ∀ {x y : FundamentalGroupoid Y} (p : x ⟶ y) (a : L.obj x), E y.as (L.map p a) = N.map p (E x.as a)

namespace Reduction
variable {L : LocalSystems.integral.{v,u} Y} {N : LocalSystems.integral.{0,u} Y} (H : Reduction L N)
abbrev Cc (L : LocalSystems.integral.{v,u} Y) (m : ℕ) :=
  LocalSystems.Cochain (X:=TopCat.of Y) L m

def co (m : ℕ) : Cc L m →+ Co N m :=
  AddMonoidHom.mk' (fun z s => H.E (vertex s 0) (z s))
    (by intro a b; funext s;exact map_add _ _ _)

lemma down {x y : Y} (p : PathClass x y) (a : L.obj ⟨y⟩) :
    H.E x (back L p a) = lifted N p (H.E y a) :=
  H.nat ((Groupoid.isoEquivHom (FundamentalGroupoid.mk x)
    (FundamentalGroupoid.mk y)).symm (FundamentalGroupoid.fromPath p)).inv a

lemma cob (z : Cc L n) :
    δ N n (H.co n z) = H.co (n+1) (LocalSystems.coboundary (X:=TopCat.of Y) L n z) := by
  funext s
  change LocalSystems.coboundary (X:=TopCat.of Y) N n (H.co n z) s =
    H.E (vertex s 0) (LocalSystems.coboundary (X:=TopCat.of Y) L n z s)
  rw [Compare.coboundary_eval,Compare.coboundary_eval,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun a => (-1 : ℤ)^i.val • a) (H.nat
    ((Groupoid.isoEquivHom _ _).symm (simplexArrow (SimplexCategory.δ i).op s)).inv
    (z (face i s))).symm

lemma eval (z : Cc L (n+1)) (d : C(Disk (n+1),Y)) (q : C(UnitCube n,Sphere (n+1))) :
    read (H.co _ z) d q = H.E _ (valueOn z d q) := by
  unfold read valueOn
  simp only [Finsupp.sum,map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  let b := (cone q).comp (simplexEquiv _ _ i)
  exact congrArg (fun v => (DiskSpec.boxChain ℤ (n+1)) i • v)
    (H.down ⟦(Difference.radius (b (.single 0))).map d.continuous⟧
      (z ((simplexEquiv (TopCat.of Y) _).symm (d.comp b)))).symm
end Reduction

section Transfer
variable [CWStructure X] [CWStructure Y] {V : VBundle ℝ X} {m : V.Metric}
    (L : TransportSystem V m j n) (a : ∀ x, D V m j x) (g : CellularMap Y X)
abbrev upPoints : C3_10.Spec.Points ((ContinuousMap.id X).comp g.map) (projection V m j) :=
  fun y => atFiber V m j _ (a (g.map y))

def shrink : Reduction (C3_10.Spec.coeff (C3_10.Spec.induced L g) (upPoints a g))
    (PullGeometry.restrictSystem g.map (localSystem L a)) where
  E x := (bridge L a _ (a (g.map x))).symm
  nat {x y} p v := by
    change (bridge L a _ (a (g.map y.as))).symm (L.T (p.map g.map) _ _ v) =
      smallMap L a (p.map g.map) ((bridge L a _ (a (g.map x.as))).symm v)
    simp only [smallMap,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
    rfl

lemma co_closed (z : BigCo (C3_10.Spec.induced L g) (upPoints a g) (n+3))
    (h : IsClosedCo (L:=C3_10.Spec.induced L g) (a:=upPoints a g) z) :
    δ _ (n+3) ((shrink L a g).co _ z) = 0 := by
  unfold IsClosedCo at h
  rw [Reduction.cob,h,map_zero]

lemma co_same (v w : BigCo (C3_10.Spec.induced L g) (upPoints a g) (n+3))
    (h : BigSame (C3_10.Spec.induced L g) (upPoints a g) v w) :
    Same _ ((shrink L a g).co _ v) ((shrink L a g).co _ w) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨(shrink L a g).co _ t,((shrink L a g).cob t).trans (by rw [ht,map_sub])⟩

variable [ParacompactSpace X]

lemma back_to_frame (x : X) (d : D V m j x)
    (u : M n (atFiber V m j x (a x))) (q : CubeMap (n+2) d)
    (h : L.T (.refl x) (atFiber V m j _ (a x)) (atFiber V m j _ d) u =
      Additive.ofMul (cubeClass (cubeMap (⟨asHomeoMap (atFiber V m j x),rfl⟩ :
        PointedMap _ _ d (atFiber V m j x d)) q))) :
    (bridge L a x (a x)).symm u = ((higher L a).e x d (cubeClass q)).toAdd := by
  apply congrArg (bridge L a x (a x)).symm
  let y := atFiber V m j x (a x)
  let b := atFiber V m j x d
  have eq := DFunLike.congr_fun (L.comp (.refl x) (.refl x) y b y) u
  rw [Path.Homotopic.Quotient.refl_trans,L.unit] at eq
  exact eq.trans (congrArg (L.T (.refl x) b y) h)

lemma co_eval (s : Section (pullInc (inc V m j) g.map) (n+2))
    (w : BigCo (C3_10.Spec.induced L g) (upPoints a g) (n+3))
    (h : Valid V m g.map (C3_10.Spec.induced L g) (upPoints a g) s w)
    (c : Cell Y (n+3)) (T : Chart (pullInc (inc V m j) g.map) (characteristic Y (n+3) c))
    (Q : HObChange.Spec.Orientation (n+2)) :
    read ((shrink L a g).co _ w) (characteristic Y _ c) Q.q =
      ((higher L a).e _ _ (onSphere Q (PullGeometry.pulledRim V m g.map s c T))).toAdd := by
  rw [Reduction.eval]
  let k := PullGeometry.pulledRim V m g.map s c T
  exact back_to_frame L a _ _ _ (cubeAt Q k) (h.2.2 Q c T)

theorem connected_small [ConnectedSpace Y] (hr : V.rank = j+(n+3))
    (s₀ : Section (pullInc (inc V m j) g.map) (n+2)) :
    ∃ z : Z (PullGeometry.restrictSystem g.map (localSystem L a)) (n+3),
      (∀ s : Section (pullInc (inc V m j) g.map) (n+2),
        ∃ w : Z (PullGeometry.restrictSystem g.map (localSystem L a)) (n+3),
          Same _ w.val z.val ∧ Vanishes w.val ∧
          ∀ (c : Cell Y (n+3)) (T : Chart (pullInc (inc V m j) g.map) (characteristic Y (n+3) c))
            (Q : HObChange.Spec.Orientation (n+2)),
          read w.val (characteristic Y _ c) Q.q =
            ((higher L a).e _ _ (onSphere Q (PullGeometry.pulledRim V m g.map s c T))).toAdd) := by
  obtain ⟨z,hz,h⟩ := connected V m g.map (C3_10.Spec.induced L g) (upPoints a g) hr s₀
  refine ⟨⟨(shrink L a g).co _ z,co_closed L a g z hz⟩,?_⟩
  intro s
  obtain ⟨w,hw,hw'⟩ := h s
  refine ⟨⟨(shrink L a g).co _ w,co_closed L a g w hw'.1⟩,co_same L a g w z hw,
    ?_,co_eval L a g s w hw'⟩
  intro t ht
  exact (congrArg ((shrink L a g).E _) (hw'.2.1 t ht)).trans (map_zero _)
end Transfer

end JointTopology.Bundles.FrameNatural.Twisted
end
