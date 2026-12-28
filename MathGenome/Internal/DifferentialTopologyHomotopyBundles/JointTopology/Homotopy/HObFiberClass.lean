import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObFiberClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObCo
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8

noncomputable section
universe u v w
namespace JointTopology.Homotopy.HObFiberClass
open CategoryTheory P202Specs.Topology HCG.Spec HTransport.Spec HObCo.Spec HDiskClass.Spec
open scoped unitInterval OnePoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private lemma moving {F : Absolute.{u}} (hf : sphereFormula F)
    {Y : Type u} [TopologicalSpace Y] {a b : Y} {r : ℕ}
    {d : Path a b} {i : CubeMap (r+2) a} {j : CubeMap (r+2) b}
    (W : MovingCubeHomotopy d i j) :
    F r Y a (cubeClass i) = F r Y b (cubeClass j) := by
  obtain ⟨e,_,q,hq,hb,hi,_,hQ⟩ := HCubeSphere.oriented (r+1)
  let c : CubeMap (r+2) (e ∞) := ⟨q,fun z hz => (hb z).mpr hz⟩
  obtain ⟨o,ho⟩ := hf r (e ∞) c hq hb hi
  obtain ⟨U,hU,sU,_⟩ := HCubeSphere.descent (r+1) _ q hq hb hi Y a
  obtain ⟨V,hV,sV,_⟩ := HCubeSphere.descent (r+1) _ q hq hb hi Y b
  obtain ⟨f,rfl⟩ := sU i
  obtain ⟨g,rfl⟩ := sV j
  rw [ho Y a f _ (hU f), ho Y b g _ (hV g)]
  let S := C1_1.Spec.Sphere (r+2)
  let Q : C(I × UnitCube (r+2), I × S) :=
    ⟨fun z => (z.1,q z.2),continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  have hh : Topology.IsQuotientMap Q := hQ
  let A := W.toHomotopy.toContinuousMap
  have ha : Function.FactorsThrough A Q := by
    rintro ⟨t,x⟩ ⟨s,y⟩ h
    obtain ⟨rfl,hxy⟩ := Prod.mk.inj (show (t,q x) = (s,q y) from h)
    rcases hi x y hxy with rfl | hx
    · rfl
    exact (W.boundary t x ((hb x).mp hx)).trans
      (W.boundary t y ((hb y).mp (hxy.symm.trans hx))).symm
  let B := hh.lift A ha
  have he (t : I) (x : UnitCube (r+2)) : B (t,q x) = W.toHomotopy (t,x) :=
    ContinuousMap.congr_fun (hh.lift_comp A ha) (t,x)
  let l (k : C(S,Y)) := TopCat.ofHom (⟨fun z : ULift.{u} S => k z.down,
    k.continuous.comp continuous_uliftDown⟩ : C(ULift.{u} S,Y))
  have h : TopCat.Homotopy (l f.map) (l g.map) := by
    refine { toFun := fun z => B (z.1,z.2.down)
             continuous_toFun := B.continuous.comp (continuous_fst.prodMk
               (continuous_uliftDown.comp continuous_snd))
             map_zero_left := ?_
             map_one_left := ?_ }
    · rintro ⟨z⟩
      obtain ⟨x,rfl⟩ := hq.surjective z
      exact (he 0 x).trans ((W.toHomotopy.apply_zero x).trans (ContinuousMap.congr_fun (hU f) x))
    · rintro ⟨z⟩
      obtain ⟨x,rfl⟩ := hq.surjective z
      exact (he 1 x).trans ((W.toHomotopy.apply_one x).trans (ContinuousMap.congr_fun (hV g) x))
  exact congrArg (fun k : (H (r+2)).obj (TopCat.of (ULift.{u} S)) ⟶ (H (r+2)).obj (TopCat.of Y) =>
    k (o.symm 1)) (JointTopology.Singular.homology ℤ ℤ h (↑(r+2 : ℕ))).1

open P202.Topology.CubeCollar
theorem comparison : Spec.comparison.{u,v,w} := by
  intro X _ _ _ E B _ _ _ _ f p hp r hc L b a
  obtain ⟨_,R,F,_,_,_,_,_,hs,hf,_,ha,_⟩ := C2_8.hurewicz.{u}
  refine ⟨R,F,hs,hf,?_⟩
  intro x g
  let Y := HTransport.Spec.Fiber p (f x)
  have : PathConnectedSpace Y := (hc (f x)).1
  let z : Y := Classical.choice (inferInstance : Nonempty Y)
  have inj := (ha r Y z (fun y => PathConnectedSpace.joined y z)
    (fun k hk => (hc (f x)).2 k (by omega))).1.1
  let D : M r z →+ (H (r+2)).obj (TopCat.of Y) :=
    AddMonoidHom.mk' (fun t => F r Y z t.toMul)
      (fun i j => (hs r Y z).2.1 i.toMul j.toMul)
  refine ⟨D.comp (L.T g a z).toAddMonoidHom, ?_, ?_⟩
  · intro s t h
    exact (L.T g a z).injective (congrArg Additive.ofMul (inj h))
  intro y v
  let d := PathConnectedSpace.somePath z y
  have hcomp : L.T g a y v =
      L.T (Path.Homotopic.Quotient.refl x) z y (L.T g a z v) := by
    have he := L.comp g (Path.Homotopic.Quotient.refl x) a z y
    rw [Path.Homotopic.Quotient.trans_refl] at he
    exact DFunLike.congr_fun he v
  change F r Y z (L.T g a z v).toMul = F r Y y (L.T g a y v).toMul
  rw [hcomp]
  generalize L.T g a z v = t
  obtain ⟨i,hi⟩ := P202.Topology.cubeClass_surjective t.toMul
  have ht : t = Additive.ofMul (cubeClass i) := congrArg Additive.ofMul hi.symm
  rw [ht]
  have along := (HTransport.transport p hp).2.2.1 (f x)
  have he := L.computes (Path.refl x) (ContinuousMap.id _) along z y d i (cube d i)
    ⟨lift d i⟩
  change L.T (Path.Homotopic.Quotient.refl x) z y (Additive.ofMul (cubeClass i)) =
    Additive.ofMul (cubeClass (cube d i)) at he
  rw [he]
  exact moving hf (lift d i)

end JointTopology.Homotopy.HObFiberClass
