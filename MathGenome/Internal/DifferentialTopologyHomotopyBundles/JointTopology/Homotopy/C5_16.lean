import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_16
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HEvenSphere
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_10
import Mathlib.LinearAlgebra.Dual.Lemmas
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Homotopy.C5_16
open P202.Cellular P202Specs.Topology HPi.Spec HLocalData.Spec HCG.Spec
open HUniversalPrimitive.Spec HUniversal.Spec PL PL.Integration
open CategoryTheory P202Specs.SingularChains P202Specs.CupProduct
open HHirschDisk.Bridge
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
open HomologicalComplex P202Specs.UniversalCoefficientsCohomology
lemma detect {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (h : Function.Bijective (hPullback ℚ f n)) :
    IsIso ((P202Specs.SingularChains.homologyFunctor ℚ ℚ (n : ℤ)).map f) := by
  let F := (ordinaryFunctor ℚ ℚ).map f
  let L := (homologyMap F (n : ℤ)).hom
  let ev (Z : TopCat.{0}) := evaluation ℚ ℚ (ordinaryComplex ℚ ℚ Z) (n : ℤ)
  have bij (Z : TopCat.{0}) : Function.Bijective (ev Z) :=
    P202.UniversalCoefficients.evaluation_bijective ℚ _ _
  have sq : L.dualMap ∘ ev Y = ev X ∘ hPullback ℚ f n := by
    funext a
    apply LinearMap.ext
    intro z
    have e := P202.UniversalCoefficientsCohomology.evaluation_natural ℚ ℚ ℚ F
      LinearMap.id (n : ℤ) a z
    rw [P202.UniversalCoefficientsCohomology.dualMap_id] at e
    exact e.symm
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective L
  apply LinearMap.dualMap_bijective_iff.mp
  apply (Function.Bijective.of_comp_iff _ (bij Y)).mp
  rw [sq]
  exact (bij X).comp h

lemma lineBasis : ∃ b : Module.Basis Unit ℚ (ℚ →ₗ[ℚ] ℚ), b () = LinearMap.id := by
  let e := LinearMap.ringLmapEquivSelf ℚ ℚ ℚ
  refine ⟨(Module.Basis.singleton Unit ℚ).map e.symm,?_⟩
  rw [Module.Basis.map_apply,Module.Basis.singleton_apply]
  exact e.symm_apply_eq.mpr rfl

variable {S : SimplexSystem} {P : PolynomialForms.{0} S}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma singularBij (f : C(X,Y)) (hf : (pull P f).IsQuasiIso) (n : ℕ) :
    Function.Bijective (hPullback ℚ (TopCat.ofHom f) n) := by
  obtain ⟨J,hJ⟩ := (DeRham.comparisonTheorem P).1
  obtain ⟨G,_,_,hc,hn,_,_,_,_,ha⟩ := (DeRham.comparisonTheorem P).2 J hJ
  let d : IntegrationData P := ⟨G,hc,hn,fun T => (ha T (Layers.absSub T)).1,
    fun T => (ha T (Layers.absSub T)).2⟩
  let F : ∀ i, Hs Y i →+ Hs X i := fun i => (hPullback ℚ (TopCat.ofHom f) i).toAddMonoidHom
  have sq (a : HStar ℚ (TopCat.of Y)) :
      total d X (DirectSum.map F a) = (pull P f).onCohomology (total d Y a) := by
    induction a using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add a b h k => rw [map_add,map_add,h,k,map_add,map_add]
    | of i x =>
      rw [DirectSum.map_of,HHirschDisk.Bridge.total_of,HHirschDisk.Bridge.total_of]
      exact natural d f x
  constructor
  · intro x y e
    apply inj d Y n
    apply hf.1
    rw [← natural d f,← natural d f,e]
  · intro x
    obtain ⟨y,hy⟩ := hf.2 (toPL d X n x)
    obtain ⟨a,rfl⟩ := (total_bijective d Y).2 y
    have e := (total_bijective d X).1 ((sq a).trans (hy.trans (HHirschDisk.Bridge.total_of d x).symm))
    have h := congrArg (fun z : HStar ℚ (TopCat.of X) => z n) e
    dsimp only at h
    rw [DirectSum.map_apply,DirectSum.of_eq_same] at h
    exact ⟨a n,h⟩

open private all_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakStage
lemma homology (f : C(X,Y)) (hf : (pull P f).IsQuasiIso) :
    HWeakStage.Spec.equivalence ℚ (TopCat.ofHom f) := by
  apply (all_iff ℚ ℚ (TopCat.ofHom f)).mpr
  apply (quasiIso_iff _).mpr
  intro n
  apply (quasiIsoAt_extendMap_iff _ (degreeEmbedding 0) (j := n) (j' := (n : ℤ))
    (by simp [degreeEmbedding])).mp
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    (detect _ n (singularBij f hf n))

def special (n i : ℕ) := i+1 = n ∨ Even n ∧ i+1 = 2*n-1

def patternAt (n : ℕ) (y : Y) : Prop :=
  ∀ i, (special n i → Nonempty (positivePi i Y y ≃* Multiplicative ℚ)) ∧
    (¬ special n i → Subsingleton (positivePi i Y y))

lemma move {n : ℕ} {x : X} {y : Y} (h : patternAt n y)
    (e : ∀ i, Nonempty (positivePi i X x ≃* positivePi i Y y)) : patternAt n x := by
  intro i
  obtain ⟨a⟩ := e i
  exact ⟨fun hi => (h i).1 hi |>.map a.trans,fun hi => by
    let := (h i).2 hi
    exact a.injective.subsingleton⟩

lemma models (P : PolynomialForms.{0} S) (r : ℕ) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : Generated B) (_ : PathConnectedSpace B)
      (f : C(C1_1.Spec.Sphere (r+2),B)) (x : C1_1.Spec.Sphere (r+2)),
      patternAt (r+2) (f x) ∧ (pull P f).IsQuasiIso := by
  obtain ⟨J,hJ⟩ := (DeRham.comparisonTheorem P).1
  obtain ⟨b,hb⟩ := lineBasis
  obtain ⟨B,t,c,M,_⟩ := C3_5.existence.1 ℚ (r+1)
  by_cases hr : Even (r+2)
  · obtain ⟨Z,tz,cz,N,_⟩ := C3_5.existence.1 ℚ (r+r+3)
    obtain ⟨_,_,ev⟩ := HEvenSphere.evenSphere P J hJ
    obtain ⟨_,_,_,_,_,_,k,_,_,_,_,_,_,_,_,_,_,_,x,_,f,_,_,_,⟨pc,l,u,z⟩,q⟩ :=
      ev b hb r hr B Z M N
    refine ⟨_,_,inferInstance,pc,f,x,?_,q⟩
    intro i
    constructor
    · rintro (hi|⟨_,hi⟩)
      · rw [show i = r+2-1 by omega]
        exact l
      · rw [show i = 2*(r+2)-2 by omega]
        exact u
    · exact fun h => z i (fun e => h (.inl e)) (fun e => h (.inr ⟨hr,e⟩))
  obtain ⟨h,hn,step⟩ := HEMInduct.inductionStep P J hJ
  obtain ⟨k,kn,free⟩ := C5_15.rationalEM P J hJ
  obtain ⟨pc,⟨a,ha⟩,compute⟩ := step ℚ b r B M
  have fr := HEvenSphere.freeChange P J b hb r (fun _ _ _ x => C3_6.scale hn kn r x)
    (fun b' => (free ℚ b' r).1)
  obtain ⟨sq,nz,span⟩ := (compute fr a ha).2.2 (Nat.not_even_iff_odd.mp hr)
  obtain ⟨x,g,gx,fund,ps⟩ := HEvenSphere.fundamentalMap P J hJ h hn b hb M a ha
  refine ⟨B,t,C1_6.cwGenerated B,pc,g,x,?_,?_⟩
  · rw [gx]
    intro i
    constructor
    · rintro (hi|⟨he,_⟩)
      · rw [show i = r+1 by omega]
        exact ⟨M.label⟩
      · contradiction
    · exact fun h => M.vanishes i (fun e => h (.inl (by omega)))
  let v := Ideal.Quotient.mk (Alg P B).boundaries
    (⟨(a ()).val,(ha ()).1⟩ : (Alg P B).cycles)
  have tr : HEvenSphere.Spec.Truncated (Alg P B) (r+2) v := by
    refine ⟨⟨⟨(a ()).val,(ha ()).1⟩,(a ()).property,rfl⟩,sq,?_,?_⟩
    · rintro ⟨p,q⟩ ⟨s,t⟩ eq
      change p • (1 : (Alg P B).Cohomology) + q • v = s • 1 + t • v at eq
      have e : p - s = 0 := (compute fr a ha).1 _ ((t-q) • 1) (by
        change _ = v * _
        rw [mul_smul_comm,mul_one,sub_smul,sub_smul]
        exact sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm _ _)))
      obtain rfl := sub_eq_zero.mp e
      have hq := (smul_eq_zero.mp (show (q-t) • v = 0 by
        rw [sub_smul,sub_eq_zero]; exact add_left_cancel eq)).resolve_right nz
      rw [sub_eq_zero.mp hq]
    · intro y
      obtain ⟨p,q,e⟩ := span y
      exact ⟨(p,q),e.symm⟩
  apply HEvenSphere.quasiOfBasis (pull P g) tr
  have hd : (Alg P (C1_1.Spec.Sphere (r+2))).d (res P g _ (a ())).val = 0 := by
    change (Alg P _).d ((pull P g).toAlgHom (a ()).val) = 0
    rw [← (pull P g).chain,(ha ()).1,map_zero]
  exact HEvenSphere.sphereBasis P J hJ x _ hd fund

open private coeff changeCoeff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_9
open private criterion from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_10

lemma localModel [CWStructure Y] [PathConnectedSpace Y] (y : ↥(skeleton Y 0))
    (r : ℕ) (h : patternAt (r+2) y.val) : C5_1.Spec.rLocal Set.univ y := by
  refine ⟨HChangeStep.simpleOfPi y.val ((h 0).2 ?_),?_⟩
  · unfold special
    omega
  intro j
  by_cases hj : special (r+2) (j+1)
  · obtain ⟨e⟩ := (h (j+1)).1 hj
    let : Module (localRing Set.univ) ℚ := Module.compHom ℚ coeff.toRingEquiv.toRingHom
    let d : additivePi (j+1) Y y.val ≃+ ℚ := MulEquiv.toAdditive e
    exact ⟨d.module (localRing Set.univ)⟩
  · have hz := (h (j+1)).2 hj
    apply (C5_1.moduleCriterion _ _).mpr
    intro s
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨a,Subsingleton.elim _ _⟩⟩

/-- Use the locality argument of rational Whitehead on the map from X itself.
It therefore has the universal property of localization at all primes. -/
lemma universal [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    (x : ↥(skeleton X 0)) (y : ↥(skeleton Y 0))
    (f : PointedMap X Y x.val y.val) (hf : homologyEquivalence ℚ f) :
    C5_6.Spec.universal Set.univ f := by
  intro Z t c z hz
  let := hz.1
  obtain ⟨F,b,e⟩ := HLocalTest.locality ℚ z.val z.property (criterion z hz)
    x.property y.property f hf
  have eq : F = C5_1.Spec.precompose f z.val := by
    funext a
    exact Quotient.inductionOn a e
  exact eq ▸ b

lemma transfer [CWStructure X] [CWStructure Y] [SimplyConnectedSpace X] [PathConnectedSpace Y]
    (x : ↥(skeleton X 0)) (y : ↥(skeleton Y 0))
    (f : PointedMap X Y x.val y.val) (hf : homologyEquivalence ℚ f)
    (r : ℕ) (h : patternAt (r+2) y.val) (j : ℕ) :
    Nonempty (scalarExtension ℚ (additivePi (j+1) X x.val) ≃+ additivePi (j+1) Y y.val) := by
  obtain ⟨Z,t,c,z,g,hz,_,lab,univ⟩ := C5_6.localization Set.univ x
  obtain ⟨a,b,_,_,⟨l⟩,⟨u⟩⟩ := C5_6.uniqueness Set.univ x z y g f hz (localModel y r h)
    univ (universal x y f hf)
  have w : weakEquivalence a.val :=
    HWeakLaws.ofHomotopyInverse ⟨b.val,⟨l.toHomotopy⟩,⟨u.toHomotopy⟩⟩
  let k : PointedMap Z Y z.val y.val := ⟨a.val,a.property⟩
  let e := MulEquiv.ofBijective (induced (j+1) k) (HChangeStep.weakBij k w _)
  obtain ⟨d,_⟩ := lab j
  exact ⟨(d.trans (changeCoeff _)).symm.trans (MulEquiv.toAdditive e)⟩

lemma pathEquiv [PathConnectedSpace X] (x y : X) (i : ℕ) :
    Nonempty (positivePi i X x ≃* positivePi i X y) := by
  obtain ⟨d⟩ := PathConnectedSpace.joined x y
  obtain ⟨e,_⟩ := (C1_3.existence.1 X x y d i).1
  exact ⟨e⟩

lemma approximate [CWStructure X] [Generated Y] [PathConnectedSpace Y]
    (x : ↥(skeleton X 0)) (f : C(X,Y)) (hf : (pull P f).IsQuasiIso)
    (n : ℕ) (y : Y) (h : patternAt n y) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CWStructure Z) (_ : PathConnectedSpace Z)
      (z : ↥(skeleton Z 0)) (g : PointedMap X Z x.val z.val),
      homologyEquivalence ℚ g ∧ patternAt n z.val := by
  let := C1_6.cwGenerated X
  obtain ⟨Z,t,c,z,p,hz,pc,w⟩ := HChangeStep.approximation (f x.val)
  let := C1_6.cwGenerated Z
  let F : PointedMap X Y x.val (f x.val) := ⟨f,rfl⟩
  obtain ⟨g,H⟩ := HChangeStep.liftBased x.property p w F
  refine ⟨Z,t,c,pc,⟨z,hz⟩,g,?_,move (move h (pathEquiv (f x.val) y)) ?_⟩
  · exact HChangeStep.liftHomology ℚ (PointedMap.id x.val)
      (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl X))
      F (homology f hf) p w g H
  · exact fun i => ⟨MulEquiv.ofBijective (induced i p) (HChangeStep.weakBij p w i)⟩

theorem sphereHomotopy : Spec.sphereHomotopy := by
  intro n hn x
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨p,⟨cw,_,_,_,_,_,_,_,sk⟩,_,pc,low⟩ := HSphereConn.sphere (r+2) (by omega)
  let := pc (by omega)
  let := HChangeStep.simpleOfPi p (low 0 (by omega) p)
  refine ⟨low 0 (by omega) x,?_⟩
  have hp : p ∈ skeleton (C1_1.Spec.Sphere (r+2)) 0 := by
    erw [sk 0 (by omega)]
    rfl
  obtain ⟨S⟩ := C5_11.construction.{0}.1
  obtain ⟨P⟩ := C5_11.construction.{0}.2 S
  obtain ⟨Y,t,k,pcY,f,a,h,q⟩ := models P r
  obtain ⟨Z,tz,cz,pz,z,g,hg,groups⟩ := approximate ⟨p,hp⟩ f q _ _ h
  intro j G
  obtain ⟨e⟩ := transfer ⟨p,hp⟩ z g hg r groups j
  obtain ⟨d⟩ := pathEquiv x p (j+1)
  let u : G ≃+ additivePi (j+1) Z z.val :=
    (TensorProduct.congr (MulEquiv.toAdditive d).toIntLinearEquiv
      (LinearEquiv.refl ℤ ℚ)).toAddEquiv.trans e
  constructor
  · intro hi
    obtain ⟨v⟩ := (groups (j+1)).1 hi
    exact ⟨u.trans (MulEquiv.toAdditive v)⟩
  · intro hi he
    have hv := (groups (j+1)).2 (by
      rintro (e|⟨h,e⟩)
      · exact hi e
      · exact he h e)
    exact u.injective.subsingleton

end JointTopology.Homotopy.C5_16
