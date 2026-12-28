import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameTwisted
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace JointTopology.Bundles.FrameNatural.Twisted
open P202.Cellular P202Specs.Topology CategoryTheory P202Specs.SingularChains
open Loop Loop.Obstruction Naturality JointTopology.Homotopy HObCo.Spec HSphereConn.Spec
open HCG HCGMaps Stages.FirstGroup Top03Specs.LocalSingular
open private family from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u v
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {j n : ℕ}


open unitInterval P202.Topology

variable {V : VBundle ℝ X} {m : V.Metric} (P R : Higher V m j n)

def translate (x : X) (b : D V m j x) : Coeff P.L x ≃+ Coeff R.L x :=
  (MulEquiv.toAdditiveLeft (P.e x b)).symm.trans (MulEquiv.toAdditiveLeft (R.e x b))

lemma translate_at (x : X) (b : D V m j x) (d : HigherPi (n+2) _ b) :
    translate P R x b (P.e x b d).toAdd = (R.e x b d).toAdd := by
  change (R.e x b ((P.e x b).symm (P.e x b d))).toAdd = _
  rw [MulEquiv.symm_apply_apply]

lemma value_const (x : X) {b c : D V m j x} (p : Path b c)
    (d : CubeMap (n+2) b) (e : CubeMap (n+2) c) (W : MovingCubeHomotopy p d e) :
    (P.e x b (cubeClass d)).toAdd = (P.e x c (cubeClass e)).toAdd := by
  let H : C(I × UnitCube (n+2),D V m j x) := W.toHomotopy.toContinuousMap
  let v (t : I) : CubeMap (n+2) (p t) := ⟨H.curry t,W.boundary t⟩
  have h := P.move (ContinuousMap.const I x) p v ((frame_continuous V m (j+1) x).comp H.continuous)
  have endpoint (t : I) (y : D V m j x) (hy : p t = y)
      (a : CubeMap (n+2) y) (ha : ∀ u, H (t,u) = a.val u) :
      (P.e x (p t) (cubeClass (v t))).toAdd = (P.e x y (cubeClass a)).toAdd := by
    subst y
    have eq : v t = a := Subtype.ext (ContinuousMap.ext ha)
    rw [eq]
  rw [←endpoint 0 b p.source d W.toHomotopy.map_zero_left,
    ←endpoint 1 c p.target e W.toHomotopy.map_one_left]
  change P.L.map (𝟙 ⟨x⟩) (P.e x (p 0) (cubeClass (v 0))).toAdd = _ at h
  rw [P.L.map_id] at h
  exact h

variable [CWStructure X]
lemma translate_indep (hr : V.rank = j+(n+3)) (x : X) (b c : D V m j x)
    (z : Coeff P.L x) : translate P R x b z = translate P R x c z := by
  have := ((fiberBase V m j (n+1) hr).1 x).2.2.1 (by omega)
  obtain ⟨p⟩ := PathConnectedSpace.joined b c
  obtain ⟨w,dw⟩ := (P.e x b).surjective (Multiplicative.ofAdd z)
  obtain ⟨d,rfl⟩ := cubeClass_surjective w
  obtain ⟨e,⟨W⟩⟩ := movingCubeLift (n+1) _ b c p d
  have h : (P.e x b (cubeClass d)).toAdd = z := congrArg Multiplicative.toAdd dw
  rw [←h,translate_at,value_const P x p d e W,translate_at,value_const R x p d e W]

lemma translate_line (hr : V.rank = j+(n+3)) (p : C(I,X)) (a : ∀ x, D V m j x)
    (w : Coeff P.L (p 0)) :
    let γ := (⟦(⟨p,rfl,rfl⟩ : Path (p 0) (p 1))⟧ : PathClass (p 0) (p 1))
    translate P R (p 1) (a (p 1)) (LocalSystems.transport (X:=TopCat.of X) P.L γ w) =
      LocalSystems.transport (X:=TopCat.of X) R.L γ (translate P R (p 0) (a (p 0)) w) := by
  let := CWParacompact.base X
  let B := ULift.{u} Unit
  let o : B := ⟨()⟩
  obtain ⟨T⟩ := family V m j (⟨fun z => p z.2,p.continuous.comp continuous_snd⟩ : C(B × I,X))
  let b := a (p 0)
  obtain ⟨z,hz⟩ := (P.e _ b).surjective (Multiplicative.ofAdd w)
  obtain ⟨q,rfl⟩ := cubeClass_surjective z
  let d (t : I) : D V m j (p t) := T.move o 0 t b
  let r (t : I) : CubeMap (n+2) (d t) :=
    cubeMap (⟨asHomeoMap (T.move o 0 t),rfl⟩ : PointedMap _ _ b (d t)) q
  have h : Continuous (fun z : I × UnitCube (n+2) => inc V m j _ (r z.1 z.2)) := by
    let U := ULift.{u} (I × UnitCube (n+2))
    let f : U ≃ₜ I × UnitCube (n+2) := Homeomorph.ulift
    have ht := T.joint (fun _ : U => o) (fun _ => 0) (fun z => (f z).1)
      (fun z => q.val (f z).2) continuous_const continuous_const f.continuous.fst
      ((frame_continuous V m (j+1) (p 0)).comp (q.val.continuous.comp f.continuous.snd))
    exact ht.comp f.symm.continuous
  have eq0 (c : D V m j (p 0)) (e : c = b) (v : CubeMap (n+2) c)
      (he : ∀ u, v.val u = q.val u) : (P.e _ c (cubeClass v)).toAdd = w := by
    subst c
    rw [show v = q from Subtype.ext (ContinuousMap.ext he)]
    exact congrArg Multiplicative.toAdd hz
  have hw := eq0 _ (T.same o 0 b) (r 0) (fun u => T.same o 0 (q.val u))
  dsimp only
  rw [translate_indep P R hr _ (a (p 0)) (d 0),translate_indep P R hr _ (a (p 1)) (d 1),←hw,
    P.move p d r h,translate_at,translate_at,R.move p d r h]

def changing (hr : V.rank = j+(n+3)) (a : ∀ x, D V m j x) : Reduction P.L R.L where
  E x := translate P R x (a x)
  nat := by
    rintro ⟨x⟩ ⟨y⟩ p w
    change PathClass x y at p
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>

      revert w
      rcases p with ⟨f,hs,ht⟩
      subst x y
      exact translate_line P R hr f a

def overMap (f : C(Y,X)) {L N : LocalSystems.integral.{0,u} X} (H : Reduction L N) :
    Reduction (PullGeometry.restrictSystem f L) (PullGeometry.restrictSystem f N) where
  E y := H.E (f y)
  nat {_ _} p w := H.nat ((FundamentalGroupoid.map f).map p) w

lemma eval_change (hr : V.rank = j+(n+3)) (a : ∀ x, D V m j x) (f : C(Y,X))
    {w : Co (PullGeometry.restrictSystem f P.L) (n+3)} (d : C(Disk (n+3),Y))
    (q : C(UnitCube (n+2),Sphere (n+3))) (b : D V m j (f (d (Loop.center _))))
    (c : HigherPi (n+2) _ b)
    (h : read w d q = (P.e _ b c).toAdd) :
    read ((overMap f (changing P R hr a)).co _ w) d q = (R.e _ b c).toAdd := by
  rw [Reduction.eval]
  change translate P R (f (d (Loop.center _))) (a _) (read w d q) = _
  rw [h,translate_indep P R hr _ _ b,translate_at]

lemma Reduction.closed {L N : LocalSystems.integral.{0,u} Y} (H : Reduction L N) (z : Z L n) :
    δ _ n (H.co _ z.val) = 0 := by
  have hz : LocalSystems.coboundary (X:=TopCat.of Y) L n z.val = 0 := z.property
  rw [H.cob,hz,map_zero]

def Reduction.cyc {L N : LocalSystems.integral.{0,u} Y} (H : Reduction L N) (z : Z L n) : Z N n :=
  ⟨H.co _ z.val,H.closed z⟩
end JointTopology.Bundles.FrameNatural.Twisted
end
