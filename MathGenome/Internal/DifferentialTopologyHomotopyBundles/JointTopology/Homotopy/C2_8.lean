import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HHureCW
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.RelativeFundamentalClass Set Function
namespace JointTopology.Homotopy.C2_8
open HDiskClass.Spec HRel.Spec HReplacements.Spec HPi.Spec C1_2.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private lemma low [CWStructure X] [CWStructure Y] (i : C(X,Y))
    (hi : HCWGlueSpec.SubcomplexMap i) {d k : ℕ} (hd : skeletonLT Y d ⊆ range i)
    (hk : k < d) : skeleton Y k = i '' skeleton X k := by
  obtain ⟨_,B,hB,e,he⟩ := hi
  ext y
  constructor
  · intro hy
    obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp hy
    obtain ⟨c,hc⟩ := mem_iUnion.mp h
    have hyB : y ∈ B.carrier := hB.symm ▸ hd (mem_iUnion₂.mpr ⟨m,by omega,h⟩)
    obtain ⟨a,ha⟩ := (e m).surjective
      ⟨c,P202.Topology.HomotopyExtension.selected_of_openCell_mem B c hc hyB⟩
    have eq : characteristic Y m c = i.comp (characteristic X m a) := by
      simpa only [ha] using he m a
    obtain ⟨p,rfl⟩ := hc
    refine ⟨interiorMap X m a p,mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr ⟨a,p,rfl⟩⟩,?_⟩
    exact (DFunLike.congr_fun eq _).symm
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp hx
    obtain ⟨c,p,rfl⟩ := mem_iUnion.mp h
    exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr ⟨(e m c).val,p,DFunLike.congr_fun (he m c) _⟩⟩

private lemma piSmall [Subsingleton X] (x : X) (n : ℕ) :
    Subsingleton (positivePi n X x) := by
  constructor
  intro a b
  obtain ⟨p,hp⟩ := Quotient.exists_rep a.unop
  obtain ⟨q,hq⟩ := Quotient.exists_rep b.unop
  apply MulOpposite.unop_injective
  rw [← hp,← hq]
  exact congrArg _ (show p = q from Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))

omit [TopologicalSpace X] in
private lemma pointSet (x : X) : Subsingleton ↥({x} : Set X) :=
  ⟨fun a b => Subtype.ext ((show a.val = x from a.property).trans
    (show b.val = x from b.property).symm)⟩

private lemma kIso (hc : Continuous (HCG.forgetK (X := X))) :
    IsIso (TopCat.toSSet.map (TopCat.ofHom ⟨HCG.forgetK,hc⟩)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  let a := TopCat.toSSetObjEquiv (TopCat.of (HCG.K X)) n
  let b := TopCat.toSSetObjEquiv (TopCat.of X) n
  have bij : Bijective (fun f : C(Convexity.StdSimplex ℝ (Fin (n.unop.len+1)), HCG.K X) =>
      (⟨HCG.forgetK ∘ f,hc.comp f.continuous⟩ : C(_,X))) := by
    constructor
    · intro f g e
      exact ContinuousMap.ext fun t => HCG.forgetK.injective (DFunLike.congr_fun e t)
    · intro f
      refine ⟨⟨HCG.forgetK.symm ∘ f,?_⟩,rfl⟩
      have : T2Space (Convexity.StdSimplex ℝ (Fin (n.unop.len+1))) :=
        (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
      have := HCGMaps.raiseProbes.{0,u} (Convexity.StdSimplex ℝ (Fin (n.unop.len+1)))
      exact HCGMaps.liftContinuous f.continuous
  exact b.symm.bijective.comp (bij.comp a.bijective)

private lemma chainWeak (w : C2_4.Spec.weakHomology.{u,0}) [HCG.Spec.Generated X]
    (g : C(X,Y)) (hg : weakEquivalence g) :
    QuasiIso (K.map (TopCat.ofHom g)) := by
  obtain ⟨hc,hw⟩ := HCGMaps.weak Y
  let p : C(HCG.K Y,Y) := ⟨_,hc⟩
  let l : C(X,HCG.K Y) := ⟨_,HCGMaps.liftContinuous g.continuous⟩
  have hl : weakEquivalence l := P202.Topology.weakHomotopyEquivalence_of_comp l p hw hg
  have q : QuasiIso ((chainFunctor ℤ ℤ).map (TopCat.ofHom l)) := homotopyEquivalences_le_quasiIso _ _ _ (w l hl).1
  have : IsIso (TopCat.toSSet.map (TopCat.ofHom p)) := kIso hc
  have : IsIso (chainMap ℤ ℤ (TopCat.ofHom p)) := by
    unfold chainMap chainFunctor
    rw [Functor.comp_map]
    infer_instance
  apply (quasiIso_extendMap_iff (chainMap ℤ ℤ (TopCat.ofHom g)) (degreeEmbedding 0)).mpr
  change QuasiIso ((chainFunctor ℤ ℤ).map (TopCat.ofHom l ≫ TopCat.ofHom p))
  rw [Functor.map_comp]
  exact quasiIso_comp _ _

private lemma relIso (w : C2_4.Spec.weakHomology.{u,0})
    {P Q : Pair.{u}} [HCG.Spec.Generated P.space] [HCG.Spec.Generated P.sub]
    (g : P ⟶ Q) (hg : weakEquivalence g.map.hom) (ha : weakEquivalence g.restrict.hom)
    (i : ℕ) : IsIso ((R i).map g) := by
  have hs (D : Pair.{u}) : (sequence K D).ShortExact :=
    (shortExact_iff_degreewise_shortExact _).mpr
      (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ D)
  have q : QuasiIso (relativeMap K g) :=
    HomologySequence.quasiIso_τ₃ (sequenceMap K g) (hs P) (hs Q)
      (chainWeak w _ ha) (chainWeak w _ hg)
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp (q.quasiIsoAt (i : ℤ))

private lemma restrictWeak {A : Set X} {B : Set Y} (g : C(X,Y)) (s : MapsTo g A B)
    (i : Z → X) (hi : Topology.IsEmbedding i) (eq : A = range i)
    (f : C(Z,B)) (hf : weakEquivalence f) (he : ∀ z, g (i z) = (f z).val) :
    weakEquivalence (HRelWeak.Spec.restriction g s) := by
  subst A
  let e := hi.toHomeomorph
  let j : C(Z,range i) := ⟨e,e.continuous⟩
  apply HWeakLaws.cancelRight j _ (P202.Topology.homeomorph_weakHomotopyEquivalence e)
  rwa [show (HRelWeak.Spec.restriction g s).comp j = f from
    ContinuousMap.ext fun z => Subtype.ext (he z)]

private lemma incSurj {A : Set X} [Subsingleton A] (a : A) (n : ℕ) :
    Surjective (C1_2.inc n A a) := by
  intro b
  cases n with
  | zero =>
    apply ((HPairLow.tail _ A a).1 _ C1_2.incFormula b).mpr
    obtain ⟨y,hy⟩ := ZerothHomotopy.mk_surjective (endpoint b)
    rw [← hy,Subsingleton.elim y a]
  | succ n =>
    apply ((C1_4.exactGroups _ A a n).2.2 _ C1_2.incFormula b).mpr
    exact (piSmall a n).elim _ _

private lemma incBij {A : Set X} [Subsingleton A] (a : A) (n : ℕ) :
    Bijective (C1_2.inc (n+1) A a) := by
  obtain ⟨G,hl,h1,_⟩ := C1_2.groups X A a n
  let := G
  obtain ⟨j,hj⟩ := (C1_2.inclusion X A a).2 n G hl
  refine ⟨?_,incSurj a _⟩
  rw [← C1_2.incUnique hj]
  intro b c e
  have h : j (b / c) = constantClass (n+1) A a := by
    rw [map_div,show j b = j c from e,div_self',h1]
  obtain ⟨v,hv⟩ := ((C1_4.exactGroups _ A a (n+1)).2.1 _ hj _).mpr h
  rw [(piSmall a (n+1)).elim v 1,map_one] at hv
  exact div_eq_one.mp hv.symm

open private vertices start from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
open private proj embedding from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
open private projWeak from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWStep

private lemma baseModel {A : Set X} (x : A) (hj : ∀ a b : A, Joined a b)
    (hp : ∀ a : A, Subsingleton (positivePi 0 A a)) :
    ∃ (D : Type u) (_ : TopologicalSpace D) (_ : CWStructure D)
      (f : C(D,A)) (v : D), f v = x ∧ weakEquivalence f ∧
      ∀ k : ℕ, k < 2 → skeleton D k = {v} := by
  obtain ⟨hc,hw⟩ := HCGMaps.weak A
  let p : C(HCG.K A,A) := ⟨_,hc⟩
  let S := ULift.{u} Unit
  let s : S := ULift.up ()
  obtain ⟨W,sk⟩ := vertices S
  let j : C(S,HCG.K A) := ContinuousMap.const _ (HCG.forgetK.symm x)
  have bj : Bijective (fun a => ZerothHomotopy.mk (j a)) := by
    refine ⟨fun a b _ => Subsingleton.elim _ _,fun y => ?_⟩
    obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective y
    exact ⟨s,hw.1.1 (ZerothHomotopy.sound (hj x (p y)).some)⟩
  have small (a : HCG.K A) : Subsingleton (positivePi 0 (HCG.K A) a) :=
    ⟨fun b c => (hw.2 0 a).1 ((hp (p a)).elim _ _)⟩
  obtain ⟨D,t,c,i,g,hi,hl,he,hg⟩ := C2_2.relative S _ j 2 (by decide)
    (start j bj 2 (.inr ⟨rfl,small⟩))
  refine ⟨D,t,c,p.comp g,i s,congrArg p (DFunLike.congr_fun he s),
    (HWeakLaws.twoOfThree g p).1 hg hw,fun k hk => ?_⟩
  rw [low i hi hl hk]
  have hs : s ∈ skeleton S 0 := sk.symm ▸ mem_univ _
  have hs' : s ∈ skeleton S k := by
    obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp hs
    exact mem_iUnion₂.mpr ⟨m,by omega,h⟩
  exact Set.ext fun y => ⟨by rintro ⟨z,_,rfl⟩; rw [Subsingleton.elim z s]; rfl,
    fun h => ⟨s,hs', (mem_singleton_iff.mp h).symm⟩⟩

private lemma cylinderConnected [HCG.Spec.Generated X] [CWStructure Y] {A : Set X}
    (f : C(Y,A)) (hf : weakEquivalence f) (n : ℕ) (hn : relativeConnected n A) :
    relativeConnected n (range (cylinderIn ((⟨Subtype.val,continuous_subtype_val⟩ :
      C(A,X)).comp f))) := by
  let := C1_6.cwGenerated Y
  let g := (⟨Subtype.val,continuous_subtype_val⟩ : C(A,X)).comp f
  let p : C(cylinder g,X) := ⟨_,proj g⟩
  have hp : weakEquivalence p := projWeak g
  have s : MapsTo p (range (cylinderIn g)) A := by
    rintro _ ⟨y,rfl⟩
    exact (f y).property
  have hr := restrictWeak p s _ (embedding g) rfl f hf (fun _ => rfl)
  constructor
  · intro z
    obtain ⟨a,⟨q⟩⟩ := hn.1 (p z)
    obtain ⟨b,hb⟩ := hf.1.2 (ZerothHomotopy.mk a)
    obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective b
    refine ⟨⟨_,y,rfl⟩,?_⟩
    have e : ZerothHomotopy.mk z = ZerothHomotopy.mk (cylinderIn g y) := by
      apply hp.1.1
      exact (ZerothHomotopy.sound q).trans
        (congrArg (componentMap (⟨Subtype.val,continuous_subtype_val⟩ : C(A,X))) hb.symm)
    exact Quotient.exact e
  · intro k hk b
    let a : A := ⟨p b,s b.property⟩
    have := hn.2 k hk a
    exact (HRelWeak.comparison p s hp hr b a rfl k).1.subsingleton

private lemma transport {h : Family.{u}} (hn : natural h)
    [CWStructure Y] (B : Subcomplex Y) (b : B.carrier) (A : Set X) (x : A)
    (g : C(Y,X)) (s : MapsTo g B.carrier A) (e : g b = x.val)
    (hg : weakEquivalence g) (hr : weakEquivalence (HRelWeak.Spec.restriction g s))
    (n : ℕ) (hb : Bijective (h n Y B.carrier b) ∧
      ∀ i : ℕ, i < n+2 → Subsingleton ((R i).obj (boundaryPair Y B.carrier))) :
    Bijective (h n X A x) ∧
      ∀ i : ℕ, i < n+2 → Subsingleton ((R i).obj (boundaryPair X A)) := by
  obtain ⟨W,_⟩ := CWTopology.induced B
  let := C1_6.cwGenerated Y
  let := C1_6.cwGenerated B.carrier
  let m : boundaryPair Y B.carrier ⟶ boundaryPair X A := ⟨TopCat.ofHom g,s⟩
  have iso (i : ℕ) : Bijective ((R i).map m) := by
    have : HCG.Spec.Generated (boundaryPair Y B.carrier).space := C1_6.cwGenerated Y
    have : HCG.Spec.Generated (boundaryPair Y B.carrier).sub := C1_6.cwGenerated B.carrier
    have := relIso C2_4.weakHomology m hg hr i
    exact ConcreteCategory.bijective_of_isIso _
  constructor
  · apply (Bijective.of_comp_iff _ (HRelWeak.comparison g s hg hr b x e (n+1))).mp
    rw [show h n X A x ∘ HRel.Spec.induced (x := b) (y := x) (n+1) g s e =
        ⇑((R (n+2)).map m) ∘ h n Y B.carrier b from funext (hn n Y X B.carrier A b x g s e)]
    exact (iso (n+2)).comp hb.1
  · intro i hi
    have := hb.2 i hi
    exact (iso i).2.subsingleton

private lemma general {h : Family.{u}} (hn : natural h) (cw : HHureCW.Spec.comparison h) :
    Spec.relative h := by
  intro n X _ _ A x hj hp hc
  obtain ⟨D,t,c,f,v,hv,hf,sk⟩ := baseModel x hj hp
  let l := (⟨Subtype.val,continuous_subtype_val⟩ : C(A,X)).comp f
  obtain ⟨Y,tY,cY,i,g,hi,hl,he,hg⟩ := C2_2.relative D X l (n+2) (by omega)
    (cylinderConnected f hf (n+1) hc)
  obtain ⟨B,hB,_⟩ := hi.2
  let b : B.carrier := ⟨i v,hB.symm ▸ mem_range_self v⟩
  have eq (z : D) : g (i z) = (f z).val := DFunLike.congr_fun he z
  have s : MapsTo g B.carrier A := by
    rw [hB]
    rintro _ ⟨z,rfl⟩
    rw [eq]
    exact (f z).property
  apply transport hn B b A x g s ((eq v).trans (congrArg Subtype.val hv)) hg
    (restrictWeak g s i hi.1.isEmbedding hB f hf eq) n
  apply cw Y B b n
  · intro k hk
    rw [low i hi hl (show k < n+2 by omega),sk k hk,image_singleton]
  · rw [hB]
    exact hl

open HDiskClass (pt)

private lemma atPoint {h : Family.{u}} {f : Absolute.{u}} (hs : specializes h f)
    (n : ℕ) (x : X) (a : HigherPi (n+2) X x) :
    HDiskClass.proj n x (f n X x a) =
      h n X {x} (pt x) (C1_2.inc (n+1) _ (pt x) a) := by
  obtain ⟨q,rfl⟩ := P202.Topology.cubeClass_surjective a
  obtain ⟨t,ht,he⟩ := (hs n X x).2.2 q
  have eq : t = C1_2.restrictCube (pt x) q := Subtype.ext (ContinuousMap.ext ht)
  rw [eq] at he
  exact he

private lemma absoluteCase {h : Family.{u}} {f : Absolute.{u}} (hs : specializes h f)
    (hr : Spec.relative h) : Spec.absolute f := by
  intro n X _ _ x hj hp
  have := pointSet x
  have hc : relativeConnected (n+1) ({x} : Set X) := by
    refine ⟨fun y => ⟨pt x,hj y⟩,fun r h a => ?_⟩
    have := hp r h a.val
    exact (incSurj a r).subsingleton
  obtain ⟨hb,hv⟩ := hr n X {x} (pt x)
    (fun a b => by rw [Subsingleton.elim a b]) (fun a => piSmall a 0) hc
  refine ⟨?_,hv⟩
  have bij : Bijective (HDiskClass.proj n x) := ConcreteCategory.bijective_of_isIso _
  apply (bij.of_comp_iff' _).mp
  rw [show ⇑(HDiskClass.proj n x) ∘ f n X x =
      h n X {x} (pt x) ∘ C1_2.inc (n+1) _ (pt x) from funext (atPoint hs n x)]
  exact hb.comp (incBij (pt x) n)

private lemma absoluteNatural {h : Family.{u}} {f : Absolute.{u}} (hs : specializes h f)
    (hn : natural h) : Spec.basedNatural f := by
  intro n X Y _ _ x y k a
  have s : MapsTo k.map {x} {y} := by
    rintro _ rfl
    exact k.point
  let m : boundaryPair X {x} ⟶ boundaryPair Y {y} := ⟨TopCat.ofHom k.map,s⟩
  obtain ⟨_,_,_,_,_,sq,_⟩ := C1_2.naturality X Y {x} {y} (pt x) (pt y) k.map s k.point
  have eq := sq (n+1) _ _ C1_2.incFormula C1_2.incFormula a
  apply (ConcreteCategory.bijective_of_isIso (HDiskClass.proj n y)).1
  refine (atPoint hs n y _).trans ((congrArg (h n Y {y} (pt y)) eq.symm).trans ?_)
  refine (hn n X Y {x} {y} (pt x) (pt y) k.map s k.point _).trans ?_
  refine (congrArg (fun z => (R (n+2)).map m z) (atPoint hs n x a).symm).trans ?_
  have comm := congrArg (fun l => homologyMap l ((n+2 : ℕ) : ℤ)) (projection_map K m)
  simp only [homologyMap_comp] at comm
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom comm) (f n X x a)

theorem hurewicz : Spec.hurewicz.{u} := by
  obtain ⟨z,h,f,hz,hf,hn,ha,hc,hs,hsp,cw⟩ := HHureCW.cw.{u}
  have hr := general hn cw
  exact ⟨z,h,f,hz,hf,hn,ha,hc,hs,hsp,hr,absoluteCase hs hr,absoluteNatural hs hn⟩

end JointTopology.Homotopy.C2_8
