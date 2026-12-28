import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BAxes
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HHureOne
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularDegreeZero
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u v
namespace JointTopology.Bundles.BAxes
open JointTopology.Homotopy HPi.Spec HDiskClass.Spec Spec
open P202Specs.Topology P202Specs.CohomologyPairs P202Specs.SingularChains
open P202Specs.UniversalCoefficientsCohomology P202.UniversalCoefficientsCohomology
open CategoryTheory HomologicalComplex Function
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000

private lemma evalBij (X : TopCat.{u}) (A : Type v) [AddCommGroup A] (n : ℕ)
    [Module.Free ℤ (homology ℤ ℤ X (n : ℤ))] :
    Bijective (evaluation ℤ A (ordinaryComplex ℤ ℤ X) ((n+1 : ℕ) : ℤ)) := by
  let C := ordinaryComplex ℤ ℤ X
  let N := AlgebraicExt.resolutionFamily ℤ (C.homology (n : ℤ))
  have : Subsingleton (actualExt ℤ A C (n : ℤ)) :=
    P103.Ch11.VanishingAndFlatness.ext_projective ℤ (C.homology (n : ℤ)) A
      inferInstance N.val N.property 0
  obtain ⟨α, _, _, hx, hs, _⟩ :=
    actual_split ℤ A C (ordinary_zero ℤ X) (ordinary_free ℤ X) n
  refine ⟨fun a b hab => sub_eq_zero.mp ?_,hs⟩
  obtain ⟨z,hz⟩ := (hx (a-b)).mp (by rw [map_sub,hab,sub_self])
  rw [Subsingleton.elim z 0, map_zero] at hz
  exact hz.symm

private lemma freeZero (X : TopCat.{u}) : Module.Free ℤ (homology ℤ ℤ X 0) := by
  obtain ⟨e⟩ := P202.SingularDegreeZero.degreeZero ℤ ℤ X
  exact Module.Free.of_equiv e.symm

private lemma freeOne (X : TopCat.{u}) [PathConnectedSpace X] (x : X) (h : TrivialLoops X) :
    Module.Free ℤ (homology ℤ ℤ X 1) := by
  obtain ⟨e,_⟩ := HHureOne.hurewiczOne.{u}
  have := h x
  have : Subsingleton (Additive (Abelianization (positivePi 0 X x))) := by
    constructor
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg (fun z => Additive.ofMul (Abelianization.of z)) (Subsingleton.elim a b)
  have : Subsingleton (homology ℤ ℤ X 1) := (e X x).surjective.subsingleton
  infer_instance

private lemma precomp {G : Type u} [AddCommGroup G] {M : ModuleCat.{u} ℤ}
    (e : G ≃+ M) (A : Type v) [AddCommGroup A] :
    Bijective (fun l : M →ₗ[ℤ] A => l.toAddMonoidHom.comp e.toAddMonoidHom) := by
  constructor
  · intro l m h
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact DFunLike.congr_fun h y
  · intro l
    let g : M ≃ₗ[ℤ] G := e.symm.toIntLinearEquiv
    refine ⟨l.toIntLinearMap.comp g.toLinearMap,?_⟩
    ext a
    exact congrArg l (e.symm_apply_apply a)

theorem degreeOne : Spec.degreeOne.{u,v} := by
  intro X _ x
  obtain ⟨e,h,_⟩ := HHureOne.hurewiczOne.{u}
  have := freeZero X
  exact ⟨e X x,h X x,fun A _ => (precomp (e X x) A).comp (evalBij X A 0)⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private def left (x : X) (y : Y) : PointedMap X (X × Y) x (x,y) :=
  ⟨⟨fun z => (z,y), by fun_prop⟩,rfl⟩

private def right (x : X) (y : Y) : PointedMap Y (X × Y) y (x,y) :=
  ⟨⟨fun z => (x,z), by fun_prop⟩,rfl⟩

private def first (x : X) (y : Y) : PointedMap (X × Y) X (x,y) x :=
  ⟨ContinuousMap.fst,rfl⟩

private def second (x : X) (y : Y) : PointedMap (X × Y) Y (x,y) y :=
  ⟨ContinuousMap.snd,rfl⟩

private lemma prodExt (n : ℕ) (x : X) (y : Y) (a b : positivePi n (X × Y) (x,y))
    (h : higherInduced n (first x y) a = higherInduced n (first x y) b)
    (k : higherInduced n (second x y) a = higherInduced n (second x y) b) : a = b := by
  obtain ⟨p,rfl⟩ := P202.Topology.cubeClass_surjective a
  obtain ⟨q,rfl⟩ := P202.Topology.cubeClass_surjective b
  obtain ⟨F⟩ := (P202.Topology.higherClassEquality _ X x
    (cubeMap (first x y) p) (cubeMap (first x y) q)).mp h
  obtain ⟨G⟩ := (P202.Topology.higherClassEquality _ Y y
    (cubeMap (second x y) p) (cubeMap (second x y) q)).mp k
  apply (P202.Topology.higherClassEquality _ _ _ p q).mpr
  exact ⟨⟨F.toHomotopy.prodMk G.toHomotopy, fun t z hz =>
    Prod.ext (F.eq_fst t hz) (G.eq_fst t hz)⟩⟩

private lemma decomp (n : ℕ) (x : X) (y : Y) (a : positivePi n (X × Y) (x,y)) :
    ∃ b c, a = higherInduced n (left x y) b * higherInduced n (right x y) c := by
  refine ⟨higherInduced n (first x y) a, higherInduced n (second x y) a,?_⟩
  have same (Z : Type u) [TopologicalSpace Z] (z : Z) (b : positivePi n Z z) :
      higherInduced n (PointedMap.id z) b = b := by rw [P202.Topology.higherInduced_id]; rfl
  have const {U V : Type u} [TopologicalSpace U] [TopologicalSpace V] (u : U) (v : V)
      (b : positivePi n U u) :
      higherInduced n (⟨ContinuousMap.const _ v,rfl⟩ : PointedMap U V u v) b = 1 := by
    obtain ⟨p,rfl⟩ := P202.Topology.cubeClass_surjective b
    rfl
  have comp {U V W : Type u} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
      {u : U} {v : V} {w : W} (f : PointedMap U V u v) (g : PointedMap V W v w)
      (p : positivePi n U u) :
      higherInduced n g (higherInduced n f p) = higherInduced n (g.comp f) p := by
    rw [P202.Topology.higherInduced_comp]; rfl
  let b := higherInduced n (first x y) a
  let c := higherInduced n (second x y) a
  apply prodExt n x y
  · rw [map_mul,comp (left x y) (first x y),comp (right x y) (first x y)]
    exact ((congrArg₂ (· * ·) (same X x b) (const y x c)).trans (mul_one b)).symm
  · rw [map_mul,comp (left x y) (second x y),comp (right x y) (second x y)]
    exact ((congrArg₂ (· * ·) (const x y b) (same Y y c)).trans (one_mul c)).symm

private lemma naturalEval (A : Type v) [AddCommGroup A] (n : ℕ)
    (f : C(X,Y)) (a : Coh A n Y) (z : (H n).obj (TopCat.of X)) :
    evaluation ℤ A (ordinaryComplex ℤ ℤ (TopCat.of Y)) n a ((H n).map (TopCat.ofHom f) z) =
      evaluation ℤ A (ordinaryComplex ℤ ℤ (TopCat.of X)) n (pull A n f a) z := by
  have h := evaluation_natural ℤ A A (K.map (TopCat.ofHom f)) LinearMap.id n a z
  rw [dualMap_id] at h
  exact h.symm

private lemma detectOfSum (x : X) (y : Y) (n : ℕ)
    [Module.Free ℤ (homology ℤ ℤ (TopCat.of (X × Y)) (n : ℤ))]
    (hs : ∀ z : (H (n+1)).obj (TopCat.of (X × Y)), ∃ b c,
      z = (H (n+1)).map (TopCat.ofHom (left x y).map) b +
          (H (n+1)).map (TopCat.ofHom (right x y).map) c) :
    detects.{u,v} ((n+1 : ℕ) : ℤ) x y := by
  intro A _ a b h k
  apply (evalBij (TopCat.of (X × Y)) A n).1
  apply LinearMap.ext
  intro z
  obtain ⟨r,s,rfl⟩ := hs z
  change pull A _ (left x y).map a = pull A _ (left x y).map b at h
  change pull A _ (right x y).map a = pull A _ (right x y).map b at k
  rw [map_add,map_add,naturalEval,naturalEval,naturalEval,naturalEval,h,k]

theorem axesOne : Spec.axesOne.{u,v} := by
  intro X Y _ _ _ _ x y
  have := freeZero (TopCat.of (X × Y))
  apply detectOfSum x y 0
  obtain ⟨e,_,nat⟩ := HHureOne.hurewiczOne.{u}
  intro z
  obtain ⟨⟨p⟩,rfl⟩ := (e (TopCat.of (X × Y)) (x,y)).surjective z
  obtain ⟨b,c,rfl⟩ := decomp 0 x y p
  refine ⟨e (TopCat.of X) x (Additive.ofMul (Abelianization.of b)),
    e (TopCat.of Y) y (Additive.ofMul (Abelianization.of c)),?_⟩
  have hb := nat (TopCat.of X) (TopCat.of (X × Y)) x (x,y) (left x y) (Abelianization.of b)
  have hc := nat (TopCat.of Y) (TopCat.of (X × Y)) y (x,y) (right x y) (Abelianization.of c)
  exact (map_add (e (TopCat.of (X × Y)) (x,y)) _ _).trans (congrArg₂ (· + ·) hb hc)

open private kIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8

private lemma twoBij {f : Absolute.{u}} (ha : C2_8.Spec.absolute f)
    (hn : C2_8.Spec.basedNatural f) [PathConnectedSpace X] (x : X) (h : TrivialLoops X) :
    Bijective (f 0 X x) := by
  obtain ⟨hc,hw⟩ := HCGMaps.weak X
  let p : C(HCG.K X,X) := ⟨_,hc⟩
  let a := HCG.forgetK.symm x
  let k : PointedMap (HCG.K X) X a x := ⟨p,rfl⟩
  have j (y : HCG.K X) : Joined y a := by
    have eq : ZerothHomotopy.mk y = ZerothHomotopy.mk a :=
      hw.1.1 (ZerothHomotopy.sound (PathConnectedSpace.somePath (p y) (p a)))
    exact Quotient.exact eq
  have b := (ha 0 _ a j (by
    intro r hr y
    obtain rfl : r = 0 := by omega
    have := h (p y)
    exact (hw.2 0 y).1.subsingleton)).1
  have : IsIso (TopCat.toSSet.map (TopCat.ofHom p)) := kIso hc
  have : IsIso ((H 2).map (TopCat.ofHom p)) := by
    unfold H P202Specs.SingularChains.homologyFunctor ordinaryFunctor chainFunctor
    simp only [Functor.comp_map]
    infer_instance
  have iso : Bijective ((H 2).map (TopCat.ofHom p)) := ConcreteCategory.bijective_of_isIso _
  have hk : Bijective (higherInduced 1 k) := hw.2 1 a
  apply (hk.of_comp_iff _).mp
  rw [show f 0 X x ∘ higherInduced 1 k =
      ⇑((H 2).map (TopCat.ofHom p)) ∘ f 0 (HCG.K X) a from funext (hn 0 _ _ a x k)]
  exact iso.comp b

theorem degreeTwo : Spec.degreeTwo.{u,v} := by
  obtain ⟨_,_,f,_,_,_,_,_,hs,hf,_,ha,hn⟩ := C2_8.hurewicz.{u}
  refine ⟨f,hf,hn,?_⟩
  intro X _ _ x hx
  let e : additivePi 1 X x ≃+ (H 2).obj (TopCat.of X) :=
    ⟨Equiv.ofBijective (fun a => f 0 X x a.toMul) (twoBij ha hn x hx),
      fun a b => (hs 0 X x).2.1 _ _⟩
  have := freeOne (TopCat.of X) x hx
  exact ⟨e,fun _ => rfl,fun A _ => (precomp e A).comp (evalBij (TopCat.of X) A 1)⟩

theorem axesTwo : Spec.axesTwo.{u,v} := by
  intro X Y _ _ _ _ x y hx hy
  have h : TrivialLoops (X × Y) := by
    rintro ⟨s,t⟩
    exact ⟨fun a b => prodExt 0 s t a b ((hx s).elim _ _) ((hy t).elim _ _)⟩
  have := freeOne (TopCat.of (X × Y)) (x,y) h
  apply detectOfSum x y 1
  obtain ⟨_,_,f,_,_,_,_,_,hs,_,_,ha,hn⟩ := C2_8.hurewicz.{u}
  intro z
  obtain ⟨p,rfl⟩ := (twoBij ha hn (x,y) h).2 z
  obtain ⟨b,c,rfl⟩ := decomp 1 x y p
  exact ⟨f 0 X x b, f 0 Y y c, ((hs 0 _ (x,y)).2.1 _ _).trans
    (congrArg₂ (· + ·) (hn 0 _ _ x _ (left x y) b) (hn 0 _ _ y _ (right x y) c))⟩

end JointTopology.Bundles.BAxes
