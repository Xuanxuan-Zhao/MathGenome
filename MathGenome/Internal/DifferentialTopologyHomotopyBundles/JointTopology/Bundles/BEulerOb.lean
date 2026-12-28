import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEulerOb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerCochain
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMetric
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLoopCochain
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCircle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSphereConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObCo
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Subpath
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory P202.Cellular P202Specs.Topology P202Specs.SpheresDisks
open P202Specs.SingularChains
namespace JointTopology.EulerOb
open scoped RealInnerProductSpace
open EulerCell EulerSpec BOrientationSpec LocalSystems LinearSignSpec
open JointTopology.Homotopy ThomSpec Bundles DiskDegree
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
attribute [-instance] AddCommGroup.toIntModule
universe w

private lemma scalar {A : Type} [AddCommGroup A] (e : A ≃+ ℤ) (T : A →+ A)
    (d : ℤ) (hd : e (T (e.symm 1)) = d) (x : A) : T x = d • x := by
  have h : e x • e.symm 1 = x := by apply e.injective; simp
  apply e.injective
  rw [← h, map_zsmul T,map_zsmul e,hd,h]
  simp only [map_zsmul,zsmul_eq_mul,Int.cast_id,mul_comm]

open P202.Homology.CellularDegrees.PositiveComparison HomologicalComplex in
private lemma fromOrdinary {m : ℕ} (f : C(S (m+2),S (m+2))) (d : ℤ)
    (h : ∀ z, (P202Specs.SingularChains.homologyFunctor ℤ ℤ ((m+1 : ℕ) : ℤ)).map
      (TopCat.ofHom f) z = d • z) : Degree f d := by
  unfold Degree B
  rw [show ((m+2 : ℕ) : ℤ) - 1 = ((m+1 : ℕ) : ℤ) from by omega]
  intro z
  let X := TopCat.of (S (m+2))
  let := reducedToOrdinary_homology_isIso ℤ ℤ X m
  let e := asIso (homologyMap (reducedToOrdinary ℤ ℤ X) ((m+1 : ℕ) : ℤ))
  apply e.toLinearEquiv.injective
  change e.hom _ = e.hom _
  rw [map_zsmul]
  exact (congrArg (fun k : (reducedHomologyFunctor ℤ ℤ ((m+1 : ℕ) : ℤ)).obj X ⟶
      (P202Specs.SingularChains.homologyFunctor ℤ ℤ ((m+1 : ℕ) : ℤ)).obj X => k z)
    (reducedToOrdinary_homology_natural ℤ ℤ (TopCat.ofHom f) _)).trans (h _)

def asContinuous {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    C(X,Y) := ⟨e,e.continuous⟩

private def topIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopCat.of X ≅ TopCat.of Y where
  hom := TopCat.ofHom (asContinuous e)
  inv := TopCat.ofHom (asContinuous e.symm)
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x

private def movePi {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (m : ℕ) (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    HigherPi (m+1) X x ≃* HigherPi (m+1) Y y :=
  let a : PointedMap X Y x y := ⟨asContinuous e,h⟩
  let b : PointedMap Y X y x := ⟨asContinuous e.symm,e.symm_apply_eq.mpr h.symm⟩
  { toFun := higherInduced m a
    invFun := higherInduced m b
    map_mul' := (higherInduced m a).map_mul
    left_inv := by
      intro z
      obtain ⟨i,rfl⟩ := P202.Topology.cubeClass_surjective z
      exact congrArg cubeClass (show cubeMap b (cubeMap a i) = i from
        Subtype.ext (ContinuousMap.ext fun t => e.symm_apply_apply _))
    right_inv := by
      intro z
      obtain ⟨i,rfl⟩ := P202.Topology.cubeClass_surjective z
      exact congrArg cubeClass (show cubeMap a (cubeMap b i) = i from
        Subtype.ext (ContinuousMap.ext fun t => e.apply_symm_apply _)) }

/-- Move an arbitrary image basepoint back by a reflection and cancel
its homology action. This keeps the domain presentation fixed. -/
theorem higher : higherType := by
  have deg := C2_6.degree
  intro m p
  refine ⟨(deg m p).1,?_⟩
  intro q hq x
  obtain ⟨e,d,_,hd⟩ := (deg m p).2 q hq
  let R := (ℝ ∙ (x.val - p.val))ᗮ.reflection
  let a : S (m+3) ≃ₜ S (m+3) := R.toHomeomorph.subtype fun z => by
    change z ∈ Metric.sphere 0 1 ↔ R z ∈ Metric.sphere 0 1
    simp
  have ha : a x = p := Subtype.ext (Submodule.reflection_sub
    ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere p).symm))
  let H := HDiskClass.Spec.H.{0} (m+2)
  let L := (H.mapIso (topIso a)).toLinearEquiv
  let D := (movePi (m+1) a ha).toAdditive.trans d
  refine ⟨D.trans ((e.symm.trans (L.symm.trans e)).toAddEquiv),?_⟩
  intro f
  apply fromOrdinary (m := m+1)
  apply scalar e.toAddEquiv (H.map (TopCat.ofHom f.map)).hom.toAddMonoidHom
  let g : PointedMap _ _ x p := ⟨asContinuous a,ha⟩
  change e (H.map (TopCat.ofHom f.map) (e.symm 1)) =
    e (L.symm (e.symm (d (Additive.ofMul (cubeClass (cubeMap (g.comp f) q))))))
  rw [hd,e.symm_apply_apply]
  have he : TopCat.ofHom (g.comp f).map = TopCat.ofHom f.map ≫ (topIso a).hom := rfl
  rw [he,Functor.map_comp,ModuleCat.comp_apply]
  exact congrArg e (L.symm_apply_apply _).symm

open BCircle.Spec (turn normalize) in
private lemma circleOf (e : S 2 ≃ₜ Circle) (he : ∀ t, e (Loop.positive t) = turn t)
    (wind : BCircle.Spec.windingType) (deg : BCircle.Spec.degreeType) : circleType := by
  obtain ⟨w,hw⟩ := wind.2
  obtain ⟨d,_,_,hd⟩ := deg w hw
  refine ⟨e,w,he,hw,?_⟩
  intro f
  let g := (asContinuous e).comp (f.comp (asContinuous e.symm))
  have he' (t) : e.symm (turn t) = Loop.positive t := e.symm_apply_eq.mpr (he t).symm
  have hp : normalize (Loop.around ((asContinuous e).comp f)) = normalize (turn.map g.continuous) := by
    apply Path.ext; funext t
    change e (f (Loop.positive t)) / e (f (Loop.positive 0)) =
      e (f (e.symm (turn t))) / e (f (e.symm 1))
    rw [he',show e.symm 1 = Loop.positive 0 from (congrArg e.symm turn.source.symm).trans (he' 0)]
  let H := BCircle.Spec.H
  let L := (H.mapIso (topIso e)).toLinearEquiv
  apply fromOrdinary (m := 0)
  apply scalar (L.toAddEquiv.trans d) (H.map (TopCat.ofHom f)).hom.toAddMonoidHom
  change d (L (H.map (TopCat.ofHom f) (L.symm (d.symm 1)))) =
    (w (loopClass (normalize (Loop.around ((asContinuous e).comp f))))).toAdd
  rw [hp,← hd]
  have h : TopCat.ofHom g = (topIso e).inv ≫ TopCat.ofHom f ≫ (topIso e).hom := rfl
  rw [h,Functor.map_comp,Functor.map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply]
  rfl

private lemma degreeOfDisk {n : ℕ} {k : diskH n} (hk : Gen k)
    (δ : (DiskDegree.H n).obj (diskPair n) ≅ (B n).obj (diskPair n).sub)
    (f : SectionMap n) (d : ℤ)
    (h : (B n).map (normalized f) (δ.hom k) = d • δ.hom k) : Degree (boundary f) d := by
  let F := B n
  let i := topIso (rim n)
  have he : TopCat.ofHom (boundary f) = i.inv ≫ normalized f ≫ i.hom := rfl
  intro z
  obtain ⟨y,hy⟩ := δ.toLinearEquiv.surjective (F.map i.inv z)
  obtain ⟨a,ha⟩ := hk.2 y
  change a • k = y at ha
  change δ.hom y = F.map i.inv z at hy
  have hz : F.map i.hom (F.map i.inv z) = z := by
    rw [← ModuleCat.comp_apply,← Functor.map_comp,i.inv_hom_id,F.map_id]; rfl
  change F.map _ z = _
  rw [he,Functor.map_comp,Functor.map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply]
  rw [← hy,← ha,map_zsmul,map_zsmul,h,map_zsmul,map_zsmul,smul_comm a d]
  rw [← map_zsmul _ a, ← map_zsmul _ a,ha,hy,hz]

private lemma genOf {A : Type} [AddCommGroup A] [Module ℤ A] {x : A}
    (h : P202Specs.LocalOrientation.IsGenerator ℤ x) : Gen x := by
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ A x) h
  have he : e 1 = x := LinearMap.toSpanSingleton_apply_one ℤ _ _
  have eq : (fun d : ℤ => d • x) = e := by
    funext d
    simpa only [zsmul_eq_mul,mul_one,Int.cast_id,he] using (map_zsmul e d (1 : ℤ)).symm
  unfold Gen
  rw [eq]
  exact e.bijective

open private outwardIso boundaryEq localIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiskDegree

private lemma positiveOf (n : ℕ) :
    ∃ k : diskH n, Positive k := by
  let := localIso n
  let e := (asIso ((DiskDegree.H n).map (DiskSpec.intoLocal n))).toLinearEquiv
  obtain ⟨x,⟨hx,hg⟩,_⟩ := DLinearSign.generators ℤ n _ (ContinuousLinearEquiv.refl ℝ (DiskSpec.E n)) 1
  obtain ⟨k,hk⟩ := e.surjective x
  subst x
  refine ⟨k,?_,hx⟩
  have eq : (fun a : ℤ => a • e k) = e ∘ (fun a : ℤ => a • k) :=
    funext fun a => (map_zsmul e a k).symm
  have h : Function.Bijective (fun a : ℤ => a • e k) := genOf hg
  rw [eq] at h
  exact ⟨fun _ _ he => h.1 (congrArg e he), fun y => by
    obtain ⟨a,ha⟩ := h.2 (e y)
    exact ⟨a,e.injective ha⟩⟩

variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)

private lemma transportOf
    {k : diskH V.rank} (hk : Positive k) : Transport V O k := by
  let G := DiskDegree.H V.rank
  let z := G.map (DiskSpec.intoLocal V.rank) k
  have oriented (x : X) (a : Frame V x) :
      Oriented ℤ a 1 (G.map (induced a) z) ∧ Gen (G.map (induced a) z) := by
    obtain ⟨y,⟨hy,hg⟩,_⟩ := DLinearSign.generators ℤ V.rank _ a 1
    have h := DLinearSign.action ℤ V.rank _ _ _ a a 1 1 _ y hk.2 hy
    have hs : sign (((ContinuousLinearEquiv.refl ℝ (DiskSpec.E V.rank)).trans a).trans a.symm) = 1 := by
      have he : ((ContinuousLinearEquiv.refl ℝ (DiskSpec.E V.rank)).trans a).trans a.symm =
          ContinuousLinearEquiv.refl ℝ _ := by apply ContinuousLinearEquiv.ext; funext t; exact a.symm_apply_apply t
      rw [he]
      unfold sign
      change (if 0 < (LinearEquiv.det (LinearEquiv.refl ℝ (DiskSpec.E V.rank))).val then (1 : ℤ) else -1) = 1
      rw [LinearEquiv.det_refl]; simp
    rw [hs,Units.val_one,one_mul,one_mul,one_smul] at h
    change G.map (induced a) z = y at h
    rw [h]
    exact ⟨hy,genOf hg⟩
  refine ⟨fun x a => ?_,fun x a b => ?_,?_⟩
  · have h := (O.fiber x).bijective.comp (oriented x a).2
    unfold Gen
    simpa only [Function.comp_def,map_zsmul,coeff] using h
  · unfold coeff
    rw [BOrientation.transition V x a b _ _ (oriented x a).1 (oriented x b).1,map_zsmul]
  · intro e x y p hx hy hp d
    rw [map_zsmul]
    exact congrArg (d • ·) (O.chart e p hx hy hp _ _ (oriented _ _).1 (oriented _ _).1)

/-- Naturality of the positive boundary map transfers the determinant
computation on local homology to the normalized sphere map. -/
theorem linear : linearType := by
  intro n _ A
  obtain ⟨k,hk⟩ := positiveOf n
  apply degreeOfDisk hk.1 (outwardIso n)
  apply boundaryEq
  rw [Functor.map_comp,ModuleCat.comp_apply]
  have h := DLinearSign.action ℤ n _ _ _ _ A 1 1 _ _ hk.2 hk.2
  rw [Units.val_one,one_mul,one_mul] at h
  exact h

/-- Evaluate the relative Thom pullback on the same positive disk
generator in the source and the model fiber. -/
theorem primary : primaryType.{w} := by
  intro Y _ _ A hr I
  obtain ⟨k,hk⟩ := positiveOf A.rank
  refine ⟨k,hk,transportOf A I hk,?_⟩
  intro g v hv
  obtain ⟨s,hs⟩ := EulerCell.extension A g hr v hv
  obtain ⟨u,hu⟩ := EulerLaws.thomRep A I (by omega)
  obtain ⟨b,l,_,hb,hl,δ,hδ,he⟩ := EulerCell.comparison A g I hr v hv s hs u hu
  refine ⟨s,b,l,hs,hb,hl,δ,hδ,fun c => ⟨(he c).1,fun e => ?_⟩⟩
  obtain ⟨f,hf,h⟩ := (he c).2 e
  obtain ⟨d,hd,hread⟩ := h k k hk.1 hk.1
  exact ⟨f,d,hf,degreeOfDisk hk.1 δ f d hd,hd,hread⟩

section Radial
variable (g : V.Metric) {x : X} (a : Frame V x)

private lemma nonzero (u : Loop.UnitFiber V g x) : a.symm u.val ≠ 0 := by
  intro h
  have hu : u.val = 0 := a.symm.injective (h.trans a.symm.map_zero.symm)
  have eq : g.inner x u.val u.val = 1 := u.property
  rw [hu] at eq
  have hh := g.smul x 0 (0 : ℝ) 0
  simp [eq] at hh

private lemma quad (v : V.E x) (t : ℝ) :
    g.inner x (t • v) (t • v) = t^2 * g.inner x v v := by
  rw [g.smul,← g.symm x v (t • v),g.smul]
  simp [sq,mul_assoc]

private lemma pos (u : S V.rank) : 0 < g.inner x (a u.val) (a u.val) := by
  apply g.pos
  intro h
  have h0 := a.injective (h.trans a.map_zero.symm)
  have hn := mem_sphere_zero_iff_norm.mp u.property
  simp [h0] at hn

private lemma unscale {n : ℕ} (u : DiskSpec.E n) {t : ℝ} (ht : 0 < t) :
    ‖t • u‖⁻¹ • t • u = ‖u‖⁻¹ • u := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,smul_smul,mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ ht.ne',mul_one]

/-- Radial coordinates identify the actual metric unit fiber with the
sphere used for the degree calculation, even for a nonorthogonal frame. -/
def radialFrame : Loop.UnitFiber V g x ≃ₜ S V.rank where
  toFun u := ⟨‖a.symm u.val‖⁻¹ • a.symm u.val,by
    rw [mem_sphere_zero_iff_norm]
    simp [norm_smul,nonzero V g a u]⟩
  invFun u := ⟨(Real.sqrt (g.inner x (a u.val) (a u.val)))⁻¹ • a u.val,by
    change g.inner x (_ • _) (_ • _) = 1
    rw [quad,inv_pow,Real.sq_sqrt (pos V g a u).le,inv_mul_cancel₀ (pos V g a u).ne']⟩
  left_inv u := by
    apply Subtype.ext
    dsimp only
    have h : g.inner x u.val u.val = 1 := u.property
    rw [map_smul,a.apply_symm_apply,quad,h,mul_one,Real.sqrt_sq (by positivity),
      inv_inv,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nonzero V g a u)),one_smul]
  right_inv u := by
    apply Subtype.ext
    dsimp only
    rw [map_smul,a.symm_apply_apply,unscale _ (inv_pos.mpr (Real.sqrt_pos.mpr (pos V g a u))),
      mem_sphere_zero_iff_norm.mp u.property,inv_one,one_smul]
  continuous_toFun := by
    have h := a.symm.continuous.comp (continuous_subtype_val (p := fun v : V.E x =>
      Frames.normSq V g ⟨x,v⟩ = 1))
    exact (((h.norm.inv₀ fun u => norm_ne_zero_iff.mpr (nonzero V g a u))).smul h).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun u : S V.rank => a u.val) := a.continuous.comp continuous_subtype_val
    have c : Continuous (fun u : S V.rank => g.inner x (a u.val) (a u.val)) :=
      g.continuous.comp ((FiberBundle.continuous_totalSpaceMk (V.sum V).F (V.sum V).E x).comp
        (h.prodMk h))
    exact ((c.sqrt.inv₀ fun u => (Real.sqrt_pos.mpr (pos V g a u)).ne').smul h).subtype_mk _

lemma changeFrame (b : Frame V x) (u : Loop.UnitFiber V g x) :
    boundary (DiskSpec.intoLocal V.rank ≫ induced (a.trans b.symm)) (radialFrame V g a u) =
      radialFrame V g b u := by
  apply Subtype.ext
  change ‖b.symm (a (‖a.symm u.val‖⁻¹ • a.symm u.val))‖⁻¹ •
    b.symm (a (‖a.symm u.val‖⁻¹ • a.symm u.val)) = ‖b.symm u.val‖⁻¹ • b.symm u.val
  rw [map_smul,a.apply_symm_apply,map_smul]
  exact unscale _ (inv_pos.mpr (norm_pos_iff.mpr (nonzero V g a u)))

end Radial

/-- The normalized boundary is the prescribed partial section in radial
coordinates. In particular it has no dependence on the interior extension. -/
lemma boundarySection [CWStructure X] {g : V.Metric} {v : Partial V}
    (hv : UnitOn V g v) {s : ∀ x, V.E x} (hs : Extends V v s)
    (c : Cell X V.rank) (e : Coordinates V (chi V c))
    (f : SectionMap V.rank) (hf : ∀ x, f.map x = (e.frame x).symm (s (chi V c x)))
    (z : S V.rank) :
    boundary f z = radialFrame V g (e.frame (boundaryInclusion _ z))
      ⟨v (attachingMap _ c z),hv.2 (attachingMap _ c z)⟩ := by
  apply Subtype.ext
  let t := boundaryInclusion V.rank z
  have h : f.map t = (e.frame t).symm (v (attachingMap _ c z)) :=
    (hf t).trans (congrArg (e.frame t).symm (hs.2 (attachingMap _ c z)))
  exact congrArg (fun y : DiskSpec.E V.rank => ‖y‖⁻¹ • y) h

lemma Degree.unique {n : ℕ} (hn : 0 < n) {f : C(S n,S n)} {d e : ℤ}
    (hd : Degree f d) (he : Degree f e) : d = e := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have iso : Nonempty ((B (m+1)).obj (TopCat.of (S (m+1))) ≃ₗ[ℤ] ℤ) := by
    unfold B
    rw [show ((m+1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega]
    exact (P202.SpheresDisks.sphereHomology ℤ ℤ m m).1 rfl
  obtain ⟨u⟩ := iso
  have h := congrArg u ((hd (u.symm 1)).symm.trans (he _))
  simpa using h

/-- Frame changes multiply the integer by the determinant sign and leave
the corresponding local coefficient unchanged. -/
lemma degreeChange (hr : 2 ≤ V.rank) (g : V.Metric)
    {k : diskH V.rank} (tr : Transport V O k) {x : X} (a b : Frame V x)
    (u : C(S V.rank,Loop.UnitFiber V g x)) (d : ℤ)
    (hd : Degree ((asContinuous (radialFrame V g a)).comp u) d) :
    Degree ((asContinuous (radialFrame V g b)).comp u) (d * sign (a.trans b.symm)) ∧
    d • coeff V O k a = (d * sign (a.trans b.symm)) • coeff V O k b := by
  refine ⟨?_,by rw [tr.2.1 x a b,mul_smul]⟩
  let A := a.trans b.symm
  let t := boundary (DiskSpec.intoLocal V.rank ≫ induced A)
  have ht : TopCat.ofHom ((asContinuous (radialFrame V g b)).comp u) =
      TopCat.ofHom ((asContinuous (radialFrame V g a)).comp u) ≫ TopCat.ofHom t := by
    ext z : 1
    exact (changeFrame V g a b (u z)).symm
  intro z
  rw [ht,Functor.map_comp,ModuleCat.comp_apply,hd,map_zsmul,linear _ hr A,mul_smul]

open scoped unitInterval
open FundamentalGroupoid (fromPath)

private lemma chartAlong (g : V.Metric) (p : C(I,X))
    (u : ∀ t, C(S V.rank,Loop.UnitFiber V g (p t)))
    (hu : Continuous (fun z : I × S V.rank => (⟨p z.1,(u z.1 z.2).val⟩ : V.Total)))
    (c : BOrientationSpec.Chart V) (s t : I)
    (h : ∀ r : I, p (Set.Icc.convexComb s t r) ∈ c.val.baseSet)
    (hs : p s ∈ c.val.baseSet) (ht : p t ∈ c.val.baseSet) :
    let F := fun (i : I) (hi : p i ∈ c.val.baseSet) =>
      (asContinuous (radialFrame V g (frame V c _ hi))).comp (u i)
    (B V.rank).map (TopCat.ofHom (F s hs)) = (B V.rank).map (TopCat.ofHom (F t ht)) := by
  intro F
  let q := Set.Icc.convexComb s t
  have hq : Continuous q := by unfold q; fun_prop
  let A (z : I × S V.rank) := (frame V c _ (h z.1)).symm (u (q z.1) z.2).val
  have hc : Continuous A := by
    have hh := hu.comp ((hq.comp (continuous_fst (Y := S V.rank))).prodMk continuous_snd)
    exact (model V).symm.continuous.comp
      ((c.val.continuousOn.comp_continuous hh (fun z => c.val.mem_source.mpr (h z.1))).snd)
  have hn (z) : A z ≠ 0 := nonzero V g _ _
  let H : (F s hs).Homotopy (F t ht) :=
    { toFun := fun z => F (q z.1) (h z.1) z.2
      continuous_toFun := ((hc.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hn z)).smul hc).subtype_mk _
      map_zero_left := by intro z; simp [q]
      map_one_left := by intro z; simp [q] }
  exact (P202.PrismHomotopy.homology ℤ ℤ (f := TopCat.ofHom (F s hs))
    (g := TopCat.ofHom (F t ht)) H _).2

/-- A continuous family of sphere representatives, with freely moving
basepoints, computes forward transport of the integer obstruction.
The endpoint frames and the intervening frames may be chosen independently. -/
theorem familyTransport (hr : 2 ≤ V.rank) (g : V.Metric)
    {k : diskH V.rank} (tr : Transport V O k) (p : C(I,X))
    (u : ∀ t, C(S V.rank,Loop.UnitFiber V g (p t)))
    (hu : Continuous (fun z : I × S V.rank => (⟨p z.1,(u z.1 z.2).val⟩ : V.Total)))
    (a : ∀ t, Frame V (p t)) (d : I → ℤ)
    (hd : ∀ t, Degree ((asContinuous (radialFrame V g (a t))).comp (u t)) (d t)) :
    O.system.map (fromPath (.mk (⟨p,rfl,rfl⟩ : Path (p 0) (p 1))))
      (d 0 • coeff V O k (a 0)) = d 1 • coeff V O k (a 1) := by
  let r : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
  let v := fun t => d t • coeff V O k (a t)
  let c (x : X) : BOrientationSpec.Chart V := ⟨trivializationAt V.F V.E x,inferInstance⟩
  obtain ⟨t,h0,hm,⟨N,hN⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun x => p ⁻¹' (c x).val.baseSet) (fun x => (c x).val.open_baseSet.preimage p.continuous)
    (fun i _ => Set.mem_iUnion.mpr ⟨p i,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩)
  have step (i j : I) (b : BOrientationSpec.Chart V)
      (h : ∀ l, r.subpath i j l ∈ b.val.baseSet) :
      O.system.map (fromPath (.mk (r.subpath i j))) (v i) = v j := by
    have hi : p i ∈ b.val.baseSet := (r.subpath i j).source ▸ h 0
    have hj : p j ∈ b.val.baseSet := (r.subpath i j).target ▸ h 1
    obtain ⟨di,ei⟩ := degreeChange V O hr g tr (a i) (frame V b _ hi) (u i) _ (hd i)
    obtain ⟨dj,ej⟩ := degreeChange V O hr g tr (a j) (frame V b _ hj) (u j) _ (hd j)
    have eq := chartAlong V g p u hu b i j h hi hj
    unfold Degree at di
    rw [eq] at di
    have same := Degree.unique (by omega : 0 < V.rank) di dj
    unfold v
    rw [ei,ej,same]
    exact tr.2.2 b (r.subpath i j) hi hj h _
  have all (n : ℕ) :
      O.system.map (fromPath (.mk (r.subpath 0 (t n)))) (v 0) = v (t n) := by
    induction n with
    | zero =>
      rw [h0,Path.subpath_self]
      exact congrArg (fun l : O.system.obj ⟨p 0⟩ ⟶ O.system.obj ⟨p 0⟩ => l (v 0))
        (O.system.map_id _)
    | succ n ih =>
      obtain ⟨x,hx⟩ := hs n
      have h := step (t n) (t (n+1)) (c x) (by
        intro l
        have hl := Set.mem_range_self (f := ⇑(r.subpath (t n) (t (n+1)))) l
        rw [Path.range_subpath_of_le _ _ _ (hm (Nat.le_succ n))] at hl
        exact Set.image_subset_iff.mpr hx hl)
      rw [← Path.Homotopic.mk_subpath_trans_mk_subpath]
      let f := fromPath (.mk (r.subpath 0 (t n)))
      let g' := fromPath (.mk (r.subpath (t n) (t (n+1))))
      change O.system.map (f ≫ g') (v 0) = _
      rw [Functor.map_comp,ModuleCat.comp_apply]
      exact (congrArg (O.system.map g') ih).trans h
  have ha := all N
  rw [hN N le_rfl,r.subpath_zero_one] at ha
  exact ha

private lemma commSphere (c : circleType) (m : ℕ) (hm : 0 < m)
    (low : ∀ k, k+1 < m → ∀ y : S (m+1), Subsingleton (HigherPi (k+1) _ y))
    (p : S (m+1)) (a b : HigherPi 1 _ p) : a * b = b * a := by
  by_cases h : 1 < m
  · exact (low 0 h p).elim _ _
  obtain rfl : m = 1 := by omega
  obtain ⟨e,w,_⟩ := c
  let u := ((movePi 0 e (x := p) rfl).trans (higherPiOneEquiv (e p)))
  let v := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (e p) (1 : Circle)
  have ab (g h : FundamentalGroup Circle 1) : g*h = h*g := by
    apply MulOpposite.op_injective
    apply w.injective
    rw [MulOpposite.op_mul,MulOpposite.op_mul,map_mul,map_mul,mul_comm]
  apply u.injective
  rw [map_mul,map_mul]
  apply MulOpposite.unop_injective
  apply v.injective
  rw [MulOpposite.unop_mul,MulOpposite.unop_mul,map_mul,map_mul,ab]

private lemma simpleOf (c : circleType) (g : V.Metric)
    (e : ∀ x, Loop.UnitFiber V g x ≃ₜ S V.rank)
    (m : ℕ) (hm : 0 < m) (r : V.rank = m+1)
    (pc : PathConnectedSpace (S (m+1)))
    (low : ∀ k, k+1 < m → ∀ y : S (m+1), Subsingleton (HigherPi (k+1) _ y)) :
    Loop.Simple (Loop.UnitFiber V g) := by
  intro x
  have he : Nonempty (Loop.UnitFiber V g x ≃ₜ S (m+1)) := by rw [← r]; exact ⟨e x⟩
  obtain ⟨E⟩ := he
  refine ⟨E.symm.pathConnectedSpace,?_⟩
  intro a b d
  let u := (higherPiOneEquiv a).symm.trans (movePi 0 E (x := a) rfl)
  apply MulOpposite.op_injective
  apply u.injective
  rw [MulOpposite.op_mul,MulOpposite.op_mul,map_mul,map_mul,commSphere c m hm low]

private lemma buildSection [CWStructure X] (g : V.Metric) (r : 2 ≤ V.rank)
    (e : ∀ x, Loop.UnitFiber V g x ≃ₜ S V.rank)
    (result : Loop.Result (Loop.unitInc V g))
    (fill : ∀ n, 2 ≤ n → n < V.rank → ∀ f : C(S n,S V.rank),
      ∃ a : C(Disk n,S V.rank), ∀ z, a (boundaryInclusion n z) = f z) : ∃ v, UnitOn V g v := by
  have stages (n : ℕ) (hn : 1 ≤ n) (hn' : n < V.rank) :
      Nonempty (Loop.Section (Loop.unitInc V g) n) := by
    induction n,hn using Nat.le_induction with
    | base => exact result.2.1
    | succ n hn ih =>
      obtain ⟨s⟩ := ih (by omega)
      let f := characteristic X (n+1)
      let T (c : Cell X (n+1)) := (result.1 _ (f c)).some
      let E (c : Cell X (n+1)) := e (f c (Loop.center _))
      let b (c : Cell X (n+1)) : C(S (n+1),Loop.UnitFiber V g (f c (Loop.center _))) :=
        ⟨_,(T c).forward ⟨boundaryInclusion _,continuous_subtype_val.subtype_mk _⟩
          (fun z => s.val (attachingMap _ c z)) (s.cont.comp (attachingMap _ c).continuous)⟩
      choose a ha using fun c => fill (n+1) (by omega) hn' ((asContinuous (E c)).comp (b c))
      let A (c) := (asContinuous (E c).symm).comp (a c)
      obtain ⟨t,_⟩ := Loop.glue (Loop.unit_injective V g) _ s.val s.cont
        (fun c z => ((T c).e z).symm (A c z)) (fun c => (T c).backward (.id _) (A c)) (by
          intro c z
          change ((T c).e _).symm ((E c).symm (a c (boundaryInclusion _ z))) = _
          rw [ha]
          exact (congrArg ((T c).e _).symm ((E c).symm_apply_apply (b c z))).trans
            (Homeomorph.symm_apply_apply _ _))
      exact ⟨t⟩
  obtain ⟨s⟩ := stages (V.rank-1) (by omega) (by omega)
  have sec (k : ℕ) (h : V.rank-1+1 = k) :
      ∃ v : ∀ x : skeletonLT X k, Loop.UnitFiber V g x.val,
        Continuous (fun x => Loop.unitInc V g _ (v x)) := by
    subst k
    exact ⟨s.val,s.cont⟩
  obtain ⟨v,hv⟩ := sec V.rank (by omega)
  exact ⟨fun x => (v x).val, continuous_subtype_val.comp hv, fun x => (v x).property⟩

private lemma coverCircle (f : S 2 → Circle) (hf : Continuous f) (inj : Function.Injective f)
    (h : ∀ t, f (Loop.positive t) = BCircle.Spec.turn t)
    (wind : BCircle.Spec.windingType) (deg : BCircle.Spec.degreeType) : circleType := by
  have sur : Function.Surjective f := by
    intro z
    let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
    have ht := AddCircle.coe_image_Icc_eq (1 : ℝ) 0
    rw [zero_add] at ht
    obtain ⟨r,hr,he⟩ := ht.symm ▸ (Set.mem_univ (e.symm z))
    refine ⟨Loop.positive ⟨r,hr⟩,?_⟩
    rw [h]
    have eq : e (r : AddCircle (1:ℝ)) = z := (congrArg e he).trans (e.apply_symm_apply _)
    unfold e at eq
    rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one] at eq
    exact eq
  let a := Equiv.ofBijective f ⟨inj,sur⟩
  exact circleOf (Continuous.homeoOfEquivCompactToT2 (f := a) hf) h wind deg

private lemma fillOf {r : ℕ} (hr : 2 ≤ r)
    (conn : ∀ m : ℕ, 0 < m → PathConnectedSpace (S (m+1)) ∧
      ∀ k, k+1 < m → ∀ y : S (m+1), Subsingleton (HigherPi (k+1) _ y))
    (n : ℕ) (hn : 2 ≤ n) (h : n < r) (f : C(S n,S r)) :
    ∃ a : C(Disk n,S r), ∀ z, a (boundaryInclusion n z) = f z := by
  obtain ⟨m,rfl⟩ : ∃ m, r = m+3 := ⟨r-3,by omega⟩
  exact HObCo.bounds_low (r := m) (conn (m+2) (by omega)) (by omega) f

private lemma metricOf [CWStructure X] : Nonempty V.Metric := by
  let := CWParacompact.base X
  let e (x : X) : BOrientationSpec.Chart V := ⟨trivializationAt V.F V.E x,inferInstance⟩
  let U (x : X) := (e x).val.baseSet
  exact exists_bundleMetric V ⟨X,U,paracompactNumerable U (fun x => (e x).val.open_baseSet)
    (fun x => ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),fun x =>
      ⟨(e x).val,(e x).property,rfl⟩⟩

private lemma connected (sph : HSphereConn.Spec.sphere) (m : ℕ) (hm : 0 < m) :
    PathConnectedSpace (S (m+1)) ∧
      ∀ k, k+1 < m → ∀ y : S (m+1), Subsingleton (HigherPi (k+1) _ y) := by
  obtain ⟨_,_,_,p,h⟩ := sph m hm
  exact ⟨p hm,h⟩

private lemma simple (c : circleType) (sph : HSphereConn.Spec.sphere)
    (g : V.Metric) (r : 2 ≤ V.rank) (e : ∀ x, Loop.UnitFiber V g x ≃ₜ S V.rank) :
    Loop.Simple (Loop.UnitFiber V g) := by
  obtain ⟨p,h⟩ := connected sph (V.rank-1) (by omega)
  exact simpleOf V c g e (V.rank-1) (by omega) (by omega) p h

theorem circle : circleType := by
  refine coverCircle Loop.asCircle ?_ Loop.asCircle_injective ?_ BCircle.winding BCircle.degree
  · apply continuous_induced_rng.mpr
    change Continuous (fun z : S 2 => (⟨z.val 0,z.val 1⟩ : ℂ))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((show Continuous (fun z : S 2 => z.val 0) by fun_prop).prodMk
        (show Continuous (fun z : S 2 => z.val 1) by fun_prop))
  · intro t
    rw [Loop.asCircle_positive,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one]
    rfl

theorem skeleton : skeletonType.{w} := by
  intro Y _ _ A hr
  refine ⟨metricOf A,
    BOrientation.assembly A,?_⟩
  intro g
  let e (x : Y) : Loop.UnitFiber A g x ≃ₜ S A.rank :=
    radialFrame A g (frame A (BOrientation.center A x) x (BOrientation.mem A x))
  have hs := simple A circle HSphereConn.sphere g hr e
  exact buildSection A g hr e (Loop.sphere A g hs) (fillOf hr (connected HSphereConn.sphere))

end JointTopology.EulerOb
