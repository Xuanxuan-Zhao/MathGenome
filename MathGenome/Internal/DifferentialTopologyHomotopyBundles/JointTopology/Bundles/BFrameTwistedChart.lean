import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameTwistedCone
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFramePull
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObFiberClass
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace JointTopology.Bundles.FrameNatural.Twisted
open P202.Cellular P202Specs.Topology CategoryTheory
open Loop Loop.Obstruction Naturality JointTopology.Homotopy HObCo.Spec HSphereConn.Spec
open HCG HCGMaps unitInterval HTransport.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (V : VBundle ℝ X) (m : V.Metric) {j n : ℕ} (f : C(Y,X))
open P202.Homology.CellLocalization

abbrev framed (j : ℕ) (y : Y) := D V m j (f y)

def sectionLift [CWStructure Y] (s : Section (pullInc (inc V m j) f) n) :
    LiftOn f (projection V m j) (stage (skeletalSubcomplex Y (n+1)) (n+1)) := by
  let := P202.Topology.skeletalCWStructure (X:=Y) (n+1)
  let := C1_6.cwGenerated (↥(skeletonLT Y (n+1)))
  let a : ↥(stage (skeletalSubcomplex Y (n+1)) (n+1)) → skeletonLT Y (n+1) :=
    fun t => ⟨t.val,t.property.elim (fun h => by rw [skeletalSubcomplex_carrier] at h; exact h) id⟩
  have ca : Continuous a := continuous_subtype_val.subtype_mk _
  let r : skeletonLT Y (n+1) → Total V m j := fun y => ⟨f y.val,s.val y⟩
  have cr : Continuous r := continuous_induced_rng.mpr s.cont.snd
  have hr : Continuous (forgetK.symm ∘ r) := liftContinuous cr
  exact ⟨⟨_,hr.comp ca⟩,fun _ => rfl⟩

def atBase {j : ℕ} (x : X) (v : K (Total V m j))
    (h : projection V m j v = x) : D V m j x :=
  (atFiber V m j x).symm (forgetK.symm ⟨v,h⟩)

lemma atBase_inc {j : ℕ} (x : X) (v : K (Total V m j))
    (h : projection V m j v = x) :
    inc V m j x (atBase V m x v h) = forgetFrame V m j (forgetK v) := by
  let y : HTransport.Spec.Fiber (projection V m j) x := forgetK.symm ⟨v,h⟩
  exact congrArg (fun z => forgetFrame V m j (forgetK (HTransport.Spec.val z)))
    ((atFiber V m j x).apply_symm_apply y)

lemma atBase_mk {j : ℕ} (x : X) (a : D V m j x) :
    atBase V m x (forgetK.symm ⟨x,a⟩ : K (Total V m j)) rfl = a :=
  (atFiber V m j x).symm_apply_apply a

lemma atBase_val {j : ℕ} (x : X) (a : HTransport.Spec.Fiber (projection V m j) x) :
    atBase V m x (HTransport.Spec.val a) (forgetK a).property = (atFiber V m j x).symm a :=
  rfl

variable [CWStructure Y]
open HObCo.Spec (Transported)

def rimPoint (s : Section (pullInc (inc V m j) f) n) (c : Cell Y (n+1))
    (T : Chart (pullInc (inc V m j) f) (characteristic Y (n+1) c)) :=
  (asHomeoMap (atFiber V m j _)).comp (PullGeometry.pulledRim V m f s c T)

lemma chart_transport (s : Section (pullInc (inc V m j) f) n) (c : Cell Y (n+1))
    (T : Chart (pullInc (inc V m j) f) (characteristic Y (n+1) c))
    (k : C(↥(Sphere (n+1)),HTransport.Spec.Fiber (projection V m j)
      (f (characteristic Y (n+1) c (Loop.center _)))))
    (hk : Transported (f.comp (characteristic Y (n+1) c)) (attaching (sectionLift V m f s) c) k) :
    ContinuousMap.Homotopic (rimPoint V m f s c T) k := by
  obtain ⟨A,H,a0,a1,h0,h1,hp⟩ := hk
  let d := characteristic Y (n+1) c
  let w : C(I × ↥(Sphere (n+1)),Disk (n+1)) :=
    ⟨fun z => A (boundaryInclusion _ z.2,z.1),
      A.continuous.comp ((continuous_snd.subtype_val.subtype_mk _).prodMk continuous_fst)⟩
  let t : C(I × ↥(Sphere (n+1)),K (Total V m j)) :=
    ⟨fun z => H (z.2,z.1),H.continuous.comp continuous_swap⟩
  let r := fun z => atBase V m (f (d (w z))) (t z) (hp z.2 z.1)
  have cr : Continuous (fun z => pullInc (inc V m j) f (d (w z)) (r z)) := by
    refine (d.continuous.comp w.continuous).prodMk ?_
    exact ((forgetFrame_cont V m j).comp (forgetContinuous.comp t.continuous)).congr
      fun z => (atBase_inc V m _ _ (hp z.2 z.1)).symm
  let h : C(I × ↥(Sphere (n+1)), D V m j (f (d (Loop.center _)))) :=
    ⟨_,T.forward w r cr⟩
  have point (z : I × ↥(Sphere (n+1))) (b : Disk (n+1)) (hb : w z = b)
      (a : K (Total V m j)) (ha : t z = a) (e : projection V m j a = f (d b)) :
      h z = T.e b (atBase V m (f (d b)) a e) := by
    subst b a
    rfl
  let E := atFiber V m j (f (d (Loop.center _)))
  refine ⟨⟨(asHomeoMap E).comp h,?_,?_⟩⟩
  · intro z
    change E (h (0,z)) = _
    rw [point (0,z) _ (a0 _) _ (h0 z) rfl]
    exact congrArg E (congrArg (T.e _) (atBase_mk V m _ (s.val (attachingMap _ c z))))
  · intro z
    change E (h (1,z)) = _
    rw [point (1,z) _ (a1 _) _ (h1 z) (forgetK (k z)).property]
    exact (congrArg E (T.normalized (E.symm (k z)))).trans (E.apply_symm_apply (k z))

open HObChange.Spec (Orientation)
def cubeAt {Z : Type u} [TopologicalSpace Z] {r : ℕ} (Q : HObChange.Spec.Orientation (r+2))
    (F : C(↥(Sphere (r+3)),Z)) : CubeMap (r+2) (F Q.pole) :=
  ⟨F.comp Q.q,fun t ht => congrArg F ((Q.boundary t).mpr ht)⟩

omit [CWStructure Y] in
theorem move_constant {E : Type u} [TopologicalSpace E] {p : C(E,X)}
    {r : ℕ} (L : System f p r) {x : Y} (Q : HObChange.Spec.Orientation (r+2))
    {k k' : C(↥(Sphere (r+3)),HTransport.Spec.Fiber p (f x))}
    {a b : HTransport.Spec.Fiber p (f x)} (i : CubeMap (r+2) a)
    (hi : i.val = k.comp Q.q) (hh : ContinuousMap.Homotopic k' k)
    (w : M r b) (hw : L.T (.refl x) b a w = Additive.ofMul (cubeClass i)) :
    L.T (.refl x) b (k' Q.pole) w = Additive.ofMul (cubeClass (cubeAt Q k')) := by
  have ha : a = k Q.pole := by
    have hz : (0 : UnitCube (r+2)) ∈ CubeBoundary (r+2) := ⟨0,Or.inl rfl⟩
    exact (GenLoop.boundary i 0 hz).symm.trans ((ContinuousMap.congr_fun hi 0).trans
      (congrArg k ((Q.boundary 0).mpr hz)))
  subst a
  have hi' : i = cubeAt Q k := Subtype.ext hi
  subst i
  let γ := Path.refl x
  have path : Along p (γ.map f.continuous) (ContinuousMap.id _) := by
    exact ⟨⟨fun z => HTransport.Spec.val z.1,
      continuous_subtype_val.comp (forgetContinuous.comp continuous_fst)⟩,
      fun _ => rfl,fun a _ => (forgetK a).property,fun _ => rfl⟩
  obtain ⟨h⟩ := hh.symm
  let d : Path (k Q.pole) (k' Q.pole) :=
    ⟨⟨fun t => h (t,Q.pole),h.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      h.apply_zero _,h.apply_one _⟩
  have work : L.T (.refl x) (k Q.pole) (k' Q.pole) (Additive.ofMul (cubeClass (cubeAt Q k))) =
      Additive.ofMul (cubeClass (cubeAt Q k')) := by
    apply L.computes γ (ContinuousMap.id _) path _ _ d
    exact ⟨{ toFun := fun z => h (z.1,Q.q z.2)
             continuous_toFun := h.continuous.comp
               (continuous_fst.prodMk (Q.q.continuous.comp continuous_snd))
             map_zero_left := fun z => h.apply_zero _
             map_one_left := fun z => h.apply_one _
             boundary := fun t z hz => congrArg (fun w => h (t,w)) ((Q.boundary z).mpr hz) }⟩
  have split := DFunLike.congr_fun (L.comp (.refl x) (.refl x) b (k Q.pole) (k' Q.pole)) w
  rw [Path.Homotopic.Quotient.refl_trans, AddEquiv.trans_apply,hw] at split
  exact split.trans work

open ConeGeometry HCellularCover P202Specs.RelativeSingularChains
variable [ConnectedSpace Y] {x : Y} [CWStructure (HCover.Spec.Total x)]
    {R : Lifted (skeletalSubcomplex Y (n+3)) x}
    {L : System f (projection V m j) n} {a : C3_10.Spec.Points f (projection V m j)}

def Evaluates (L : System f (projection V m j) n)
    (a : C3_10.Spec.Points f (projection V m j))
    (s : Section (pullInc (inc V m j) f) (n+2)) (Q : HObChange.Spec.Orientation (n+2))
    (z : LocalSystems.Cochain (X:=TopCat.of Y) (C3_10.Spec.coeff L a) (n+3)) : Prop :=
  ∀ (c : Cell Y (n+3)) (T : Chart (pullInc (inc V m j) f) (characteristic Y (n+3) c)),
    let k := rimPoint V m f s c T
    L.T (.refl _) (a _) (k Q.pole) (valueOn z (characteristic Y (n+3) c) Q.q) =
      Additive.ofMul (cubeClass (cubeAt Q k))

lemma representative (U : C3_7.Model R (C3_10.Spec.coeff L a))
    (h : ∀ Q e, C3_10.Spec.Result U Q e)
    (s : Section (pullInc (inc V m j) f) (n+2)) (Q : HObChange.Spec.Orientation (n+2)) :
    ∃ v : U.co.X (n+3), U.co.d (n+3) (n+4) v = 0 ∧
       Evaluates V m f L a s Q (U.z _ v).val := by
  obtain ⟨e,t,ht,he⟩ := ConeGeometry.fundamental.{u} n Q
  let secLift := sectionLift V m f s
  obtain ⟨v,hv,ho,_⟩ := relative_obstruction U Q e (h Q e) secLift
  refine ⟨v,hv,?_⟩
  intro c T
  have hc : c ∉ (skeletalSubcomplex Y (n+3)).cells (n+3) := by
    simp [skeletalSubcomplex]
  obtain ⟨k,y,i,hk,hi,hw⟩ := oriented_value Q e t ht he U secLift v hv ho ⟨c,hc⟩
  exact move_constant f L Q i hi (chart_transport V m f s c T k hk) _ hw

end JointTopology.Bundles.FrameNatural.Twisted
end
