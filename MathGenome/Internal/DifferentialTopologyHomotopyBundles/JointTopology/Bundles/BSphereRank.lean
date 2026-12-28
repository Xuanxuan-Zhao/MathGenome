import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.EMetricSpace.Paracompact
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSphereRank
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BReductions
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BJoinChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDisjoint

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_16
noncomputable section
open CategoryTheory P202Specs.CupProduct Top03Specs.LocalSingular
namespace JointTopology.SphereRank
open BOrientationSpec BundleOrientationSpec EulerSpec SphereGysinSpec Characteristic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
attribute [-instance] AddCommGroup.toIntModule
variable {X : Type} [TopologicalSpace X]

lemma Anti.over {U : Plane X} {a : C(Sph U,Sph U)} (ha : Anti U a) :
    (j U).comp a = j U :=
  ContinuousMap.ext fun z => by have e := congrArg U.V.proj (ha z); exact e

theorem antipodal_conditional : antipodalType := by
  intro Y _ U
  let f : Sph U → U.V.Total := fun z => z.val.val
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  let b : Sph U → U.V.Total := fun z => ⟨(f z).1,-(f z).2⟩
  have hb : Continuous b := by
    simpa [b] using EulerLaws.continuousScale U.V f hf (fun _ => -1) continuous_const
  have hu (z : Sph U) : U.g.inner (b z).1 (b z).2 (b z).2 = 1 := by
    change U.g.inner (f z).1 (-(f z).2) (-(f z).2) = 1
    have hz : U.g.inner (f z).1 (f z).2 (f z).2 = 1 := z.property
    rw [← neg_one_smul ℝ (f z).2, U.g.smul, ← U.g.symm, U.g.smul, hz]
    simp
  let a : C(Sph U,Sph U) := ⟨fun z => ⟨⟨b z,(hu z).le⟩,hu z⟩,
    (hb.subtype_mk _).subtype_mk _⟩
  have ha : Anti U a := fun _ => rfl
  refine ⟨a,ha,?_,ha.over⟩
  intro z
  apply Subtype.ext
  apply Subtype.ext
  change (⟨(f z).1,- -(f z).2⟩ : U.V.Total) = f z
  rw [neg_neg]

private def doubled {V W : VBundle ℝ X} (e : V.Iso W) : (V.sum V).Iso (W.sum W) where
  equiv x := (e.equiv x).prodCongr (e.equiv x)
  continuous := by
    have h := (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous
    apply (FiberBundle.Prod.isInducing_diag W.F W.E W.F W.E).continuous_iff.mpr
    exact (e.continuous.comp h.fst).prodMk (e.continuous.comp h.snd)
  continuous_inv := by
    have h := (FiberBundle.Prod.isInducing_diag W.F W.E W.F W.E).continuous
    apply (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous_iff.mpr
    exact (e.continuous_inv.comp h.fst).prodMk (e.continuous_inv.comp h.snd)

private def transport {V W : VBundle ℝ X} (e : V.Iso W) (r : V.rank = W.rank)
    (C : Complexification V) : Complexification W where
  W := C.W
  rank := C.rank.trans r
  parts := {
    equiv := fun x => (C.parts.equiv x).trans ((doubled e).equiv x)
    continuous := (doubled e).continuous.comp C.parts.continuous
    continuous_inv := C.parts.continuous_inv.comp (doubled e).continuous_inv }
  action := by
    intro x c v
    simp only [LinearEquiv.trans_apply,C.action]
    let z := C.parts.equiv x v
    change (e.equiv x (c.re • z.1 - c.im • z.2),e.equiv x (c.im • z.1 + c.re • z.2)) =
      (c.re • e.equiv x z.1 - c.im • e.equiv x z.2,c.im • e.equiv x z.1 + c.re • e.equiv x z.2)
    simp only [map_sub,map_add,map_smul]
  conj := C.conj
  coords := by
    intro x v
    simp only [LinearEquiv.trans_apply,C.coords]
    exact Prod.ext rfl (map_neg (e.equiv x) (C.parts.equiv x v).2)

theorem stable_conditional (existsC : complexificationExistsType.{0})
    (nat : pontryaginNaturalType.{0}) (st : pontryaginStableType.{0}) : stableType := by
  intro Y _ U W F μ C B i
  obtain ⟨D⟩ := existsC (W.V.sum (L U))
  have hr : (W.V.sum (L U)).rank = (U.V.pullback (j U)).rank := by
    exact F.rank
  have h := (nat (Y := Sph U) μ C C i).2 (j U) (transport F.iso hr D)
  have e : hPullback ℤ (piS U.V U.g) _ (pontryaginValue μ C i) = pontryaginValue μ B i :=
    h.symm.trans (st μ B 1 D i)
  refine ⟨e,?_⟩
  intro a ha
  rw [← e]
  have eq : TopCat.ofHom a ≫ piS U.V U.g = piS U.V U.g := congrArg TopCat.ofHom ha.over
  have t := congrArg (fun f => hPullback ℤ f _ (pontryaginValue μ C i)) eq
  simp only [hPullback,op_comp,Functor.map_comp] at t
  simp only [hPullback,op_comp,Functor.map_comp]; exact t

theorem euler_conditional : eulerType := by
  intro Y _ U W F a D h R _
  obtain ⟨η,hη,⟨b,c,hb,hc,e⟩,_⟩ :=
    EulerLaws.natural W.V W.O W.V W.O a D.fiber D.cont rfl h R
  have neg (z : Sph U) :
      η.hom.app ⟨z⟩ (W.t.hom.app ⟨z⟩ (1 : ℤ)) = -W.t.hom.app ⟨a z⟩ (1 : ℤ) := by
    have r := hη z (generator W z)
    rw [D.sign,map_neg] at r
    simpa only [generator,LinearEquiv.apply_symm_apply] using r
  have inv (z : Sph U) (w : W.O.system.obj ⟨a z⟩) :
      η.inv.app ⟨z⟩ w = -W.t.hom.app ⟨z⟩ (W.t.inv.app ⟨a z⟩ w) := by
    apply (η.app ⟨z⟩).toLinearEquiv.injective
    change (η.app ⟨z⟩).hom ((η.app ⟨z⟩).inv w) = η.hom.app ⟨z⟩ _
    rw [Iso.inv_hom_id_apply,map_neg]
    let k : ℤ := W.t.inv.app ⟨a z⟩ w
    have ek : k • (1 : ℤ) = k := by simp
    change w = -η.hom.app ⟨z⟩ (W.t.hom.app ⟨z⟩ k)
    calc
      w = W.t.hom.app ⟨a z⟩ (k • (1 : ℤ)) := by
        rw [ek]
        exact (Iso.inv_hom_id_apply (W.t.app ⟨a z⟩) w).symm
      _ = -η.hom.app ⟨z⟩ (W.t.hom.app ⟨z⟩ (k • (1 : ℤ))) := by
        rw [map_zsmul,map_zsmul,map_zsmul,neg]
        have aux {G : Type} [AddCommGroup G] (v : G) : k • v = -(k • -v) := by
          let := AddCommGroup.toIntModule (M := G)
          simp
        exact aux _
      _ = _ := by rw [ek]
  obtain ⟨v,hv,ev⟩ := (Euler.images W.V W.O R h).2 W.t b hb
  obtain ⟨w,hw,ew⟩ := (Euler.images W.V W.O R h).2 W.t c hc
  refine ⟨-v,w,congrArg Neg.neg hv,hw,?_⟩
  funext s
  let y := postcompose (TopCat.ofHom a) s
  have eb : b.val.val s = η.inv.app ⟨vertex s 0⟩ (c.val.val y) := congrFun e s
  change -v.val.val s = w.val.val y
  rw [ev,ew,eb,inv,map_neg,neg_neg]
  change (Int.castRingHom R) ((W.t.app _).inv ((W.t.app _).hom _) : ℤ) = _
  rw [Iso.hom_inv_id_apply]
  rfl

open LocalSystems BundleOrientation
open scoped TensorProduct ChangeOfRings
variable (U : Plane X) (R : Type) [CommRing R]

private def unitBasis (x : FundamentalGroupoid X) :
    R ≃ₗ[R] (line U.V U.O R).obj x :=
  extendBasis R (Int.castRingHom R) (M := U.O.system.obj x) (U.t.app x).toLinearEquiv

private lemma unit_one (x : FundamentalGroupoid X) :
    unitBasis U R x 1 = scalarMap R _ (U.t.hom.app x (1 : ℤ)) := rfl

private lemma unit_map (x y : FundamentalGroupoid X) (p : x ⟶ y) :
    (line U.V U.O R).map p (unitBasis U R x 1) = unitBasis U R y 1 := by
  rw [unit_one,unit_one]
  change scalarMap R _ (U.O.system.map p (U.t.hom.app x (1 : ℤ))) = _
  exact congrArg (scalarMap R _) (ConcreteCategory.congr_hom (U.t.hom.naturality p) (1 : ℤ)).symm

private def lineIso : constLine R X ≅ line U.V U.O R :=
  trivialize _ (unitBasis U R) (unit_map U R)

private def twistIso : constLine R X ≅ T U.V U.O (constLine R X) :=
  trivialize _ (fun x => (unitBasis U R x).trans (TensorProduct.lid R _).symm) (by
    intro x y p
    change TensorProduct.map _ _ ((1 : R) ⊗ₜ[R] unitBasis U R x 1) =
      (1 : R) ⊗ₜ[R] unitBasis U R y 1
    rw [TensorProduct.map_tmul]
    exact congrArg (fun v => (1 : R) ⊗ₜ[R] v) (unit_map U R x y p))

private lemma cohomIso {M N : System.{0,0,0} R X} (t : M ≅ N) :
    ∃ E : ∀ q, Coh M q ≃ₗ[R] Coh N q, ∀ q, Induced (𝟙 (TopCat.of X)) (K := M)
      ((Compare.unitIso (X := TopCat.of X) M).inv ≫ t.hom) q (E q).toLinearMap := by
  let a := (Compare.unitIso (X := TopCat.of X) M).inv ≫ t.hom
  let b := (Compare.unitIso (X := TopCat.of X) N).inv ≫ t.inv
  obtain ⟨f,hf⟩ := SphereNatural.induced_exists (𝟙 (TopCat.of X)) (N := M) a
  obtain ⟨g,hg⟩ := SphereNatural.induced_exists (𝟙 (TopCat.of X)) (N := N) b
  have inv {A B : System.{0,0,0} R X} (e : A ≅ B) (q : ℕ)
      (l : Coh A q →ₗ[R] Coh B q) (m : Coh B q →ₗ[R] Coh A q)
      (hl : Induced (𝟙 (TopCat.of X)) (K := A)
        ((Compare.unitIso (X := TopCat.of X) A).inv ≫ e.hom) q l)
      (hm : Induced (𝟙 (TopCat.of X)) (K := B)
        ((Compare.unitIso (X := TopCat.of X) B).inv ≫ e.inv) q m) :
      Function.LeftInverse m l := by
    intro z
    obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨d,hd,ed⟩ := hl c
    obtain ⟨u,hu,eu⟩ := hm d
    have eq : u = c := by
      apply Subtype.ext
      apply Subtype.ext
      rw [hu,hd]
      funext s
      exact Iso.hom_inv_id_apply (e.app ⟨vertex s 0⟩) (c.val.val s)
    exact (congrArg m ed).trans (eu.trans (congrArg cl eq))
  refine ⟨fun q => { f q with invFun := g q
                              left_inv := inv t q _ _ (hf q) (hg q)
                              right_inv := inv t.symm q _ _ (hg q) (hf q) },hf⟩

private lemma convert_unit (x : FundamentalGroupoid X) (v : U.O.system.obj x) :
    (lineIso U R).hom.app x (convert R U.t x v) = scalarMap R _ v := by
  let k : ℤ := U.t.inv.app x v
  change unitBasis U R x ((k : ℤ) : R) = _
  have hk : (k : R) = k • (1 : R) := by simp
  rw [hk,map_zsmul,unit_one]
  erw [← map_zsmul,← map_zsmul]
  have e : k • (1 : ℤ) = k := by simp
  rw [e]
  exact congrArg (scalarMap R _) (Iso.inv_hom_id_apply (U.t.app x) v)

private lemma unit_gen (x : X) : P202Specs.LocalOrientation.IsGenerator ℤ (generator U x) :=
  generates ((U.t.app ⟨x⟩).toLinearEquiv.trans (U.O.fiber x).symm :
    ℤ ≃ₗ[ℤ] BOrientationSpec.H U.V x)

private lemma unit_image (x : X) :
    unitBasis U R ⟨x⟩ 1 = image U.V U.O R x (generator U x) := by
  change _ = scalarMap R _ (U.O.fiber x (generator U x))
  rw [generator,LinearEquiv.apply_symm_apply,unit_one]

private lemma contraction_eval (c : contraction U.V U.O (constLine R X))
    (hc : Canonical U.V U.O (constLine R X) c) (x : X) (r s : R) :
    c x (((twistIso U R).hom.app ⟨x⟩ r) ⊗ₜ[R] ((lineIso U R).hom.app ⟨x⟩ s)) = r * s := by
  change c x (((1 : R) ⊗ₜ[R] unitBasis U R ⟨x⟩ r) ⊗ₜ[R] unitBasis U R ⟨x⟩ s) = _
  have eq (k : R) : unitBasis U R ⟨x⟩ k = k • image U.V U.O R x (generator U x) := by
    rw [← unit_image,← map_smul,smul_eq_mul,mul_one]
  erw [eq,eq,TensorProduct.tmul_smul,TensorProduct.tmul_smul,TensorProduct.smul_tmul,TensorProduct.tmul_smul,
    map_smul,map_smul,hc x _ (unit_gen U x)]
  change s * (r * 1) = r * s
  rw [mul_one,mul_comm]

open CupCapSpec P202Specs.AlexanderWhitney
theorem gysin_conditional : gysinType := by
  intro Y _ A h K _
  let M := constLine K Y
  obtain ⟨G,laws,_⟩ := SphereGysin.sequence.{0,0,0} K
  have gl := laws A.V A.g A.O M h
  obtain ⟨c,_,_,_,hc,hm,_⟩ := gl.2.2.2
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective _ (integralEuler A.V A.O h)
  obtain ⟨d,hd,ed⟩ := (Euler.images A.V A.O K h).2 A.t z hz
  obtain ⟨e,he,ee⟩ := (Euler.images A.V A.O K h).1 z hz
  obtain ⟨E,hE⟩ := cohomIso K (twistIso A K)
  refine ⟨G A.V A.g A.O M h,E,gl,d,hd,?_⟩
  intro q b

  let t := (Compare.unitIso (X := TopCat.of Y) M).inv ≫ (twistIso A K).hom
  let l := (Compare.unitIso (X := TopCat.of Y) M).inv ≫ (lineIso A K).hom
  obtain ⟨u,hu,eu⟩ := hE q b
  obtain ⟨v,hv,ev⟩ := hm q u e he
  refine ⟨v,?_,(congrArg _ eu).trans ev⟩
  have el : e.val.val = pull (𝟙 (TopCat.of Y)) (K := M) l A.V.rank d.val.val := by
    funext s
    change e.val.val s = (lineIso A K).hom.app _ (d.val.val s)
    rw [ee,ed,convert_unit]
    rfl
  rw [hv,hu]
  funext s
  unfold contracted left
  change c _ (readFace (L := T A.V A.O M)
    (pull (𝟙 (TopCat.of Y)) (K := M) t q b.val.val) _ _ ⊗ₜ[K]
    readFace (L := line A.V A.O K) e.val.val _ _) = _
  rw [el,SphereNatural.Formula.read_pull,SphereNatural.Formula.read_pull]
  exact contraction_eval A K c hc _ _ _

open DiskSpec LinearSignSpec
open scoped Topology

/-- A family of generators coming from continuously varying frames on
neighborhoods is locally constant in the orientation covering. -/
lemma localChoiceOfFrames (V : VBundle ℝ X) (a : ∀ x, BOrientationSpec.H V x)
    (loc : ∀ x : X, ∃ (U : Set X), IsOpen U ∧ x ∈ U ∧
      ∃ b : ∀ y : U, Frame V y.val,
        (∀ v, Continuous (fun y : U => (⟨y.val,b y v⟩ : V.Total))) ∧
        ∀ y, a y.val = BOrientation.gen V (b y)) :
    LocalChoice V a := by
  intro x
  obtain ⟨U,hU,hx,b,hb,ha⟩ := loc x
  let i := BOrientation.center V x
  let := i.property
  let S := U ∩ i.val.baseSet
  have hs : IsOpen S := hU.inter i.val.open_baseSet
  let z : S := ⟨x,hx,BOrientation.mem V x⟩
  let k : S → U := fun y => ⟨y.val,y.property.1⟩
  have hk : Continuous k := continuous_subtype_val.subtype_mk _
  let f := fun y : S => (b (k y)).trans (frame V i y.val y.property.2).symm
  have hf : Continuous (fun y : S => (f y : E V.rank →L[ℝ] E V.rank)) := by
    rw [continuous_clm_apply]
    intro v
    refine (model V).symm.continuous.comp ?_
    have t := i.val.continuousOn.comp_continuous ((hb v).comp hk)
      (fun y => i.val.mem_source.mpr y.property.2)
    exact t.snd
  have hc : Continuous (fun y : S => sign (f y)) :=
    continuousOn_univ.mp (BOrientation.sign_cont f hf.continuousOn)
  let W := {y : S | sign (f y) = sign (f z)}
  have hw : IsOpen W := (isOpen_discrete ({sign (f z)} : Set ℤ)).preimage hc
  have e : ∃ u : ℤˣ, u.val = sign (f z) := by
    unfold sign
    split
    · exact ⟨1,rfl⟩
    · exact ⟨-1,rfl⟩
  obtain ⟨u,hu⟩ := e
  refine ⟨i,Subtype.val '' W,hs.isOpenMap_subtype_val _ hw,⟨z,rfl,rfl⟩,?_,u,?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property.2
  · rintro _ ⟨y,hy,rfl⟩
    refine ⟨_,BOrientation.oriented V (frame V i y.val y.property.2),?_⟩
    have he : u.val = sign (f y) := hu.trans (Eq.symm hy)
    rw [he]
    exact (ha (k y)).trans (BOrientation.transition V y.val _ _ _ _
      (BOrientation.oriented V (b (k y))) (BOrientation.oriented V _))

open Bundles Specs.Geo0702.Core.Principal
open scoped Bundles.Frames
variable {P : Type} [TopologicalSpace P] {n : ℕ}

abbrev standardSO (n : ℕ) :=
  (Frames.isometryGroup ℝ n).subtype.comp (Bundles.Reductions.special ℝ n).subtype

lemma orientLink (B : PrincipalBundle (SO n) X P) (hB : NumerablePrincipal B)
    (V : VBundle ℝ X) (g : V.Metric) (D : FrameEquivalence.Link (standardSO n) B V (some g)) :
    ∃ (U : Plane X) (M : Model U n P), M.B = B := by
  have hn := D.rank
  subst n
  let e := EuclideanSpace.equiv (Fin V.rank) ℝ
  have lifts (x : X) (p : P) (h : B.proj p = x) :
      ∃ b : Frame V x, ∀ v, D.ev p v = ⟨x,b (e.symm v)⟩ := by
    obtain ⟨b,hb,_⟩ := D.linear x p h
    refine ⟨e.trans b.toContinuousLinearEquiv, fun v => ?_⟩
    rw [hb,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have pt (x : X) : ∃ p, B.proj p = x := by
    obtain ⟨c,_,hc⟩ := B.covers x
    exact ⟨_,c.section_proj ⟨x,hc⟩⟩
  choose p hp using pt
  choose b hb using fun x => lifts x (p x) (hp x)
  let a := fun x => BOrientation.gen V (b x)
  have eq (x : X) (q : P) (hq : B.proj q = x) (d : Frame V x)
      (hd : ∀ v, D.ev q v = ⟨x,d (e.symm v)⟩) :
      a x = BOrientation.gen V d := by
    obtain ⟨k,hk,_⟩ := API.uniqueAction B (p x) q ((hp x).trans hq.symm)
    have rel (v) : d (e.symm v) = b x (e.symm (k.val.val v)) := by
      have t := D.act (p x) k v
      rw [hk,hd,hb] at t
      exact Bundle.TotalSpace.mk_inj.mp t
    have det : LinearEquiv.det (d.trans (b x).symm).toLinearEquiv = 1 := by
      have hm : (d.trans (b x).symm).toLinearEquiv =
          (e.toLinearEquiv.trans k.val.val).trans e.symm.toLinearEquiv := by
        apply LinearEquiv.ext
        intro v
        change (b x).symm (d v) = e.symm (k.val.val (e v))
        have t := rel (e v)
        rw [ContinuousLinearEquiv.symm_apply_apply] at t
        rw [t,ContinuousLinearEquiv.symm_apply_apply]
      rw [hm]
      exact (LinearEquiv.det_conj k.val.val e.symm.toLinearEquiv).trans
        (show LinearEquiv.det k.val.val = 1 from k.property)
    have s : sign (d.trans (b x).symm) = 1 := by rw [sign,det]; simp
    have t := BOrientation.transition V x _ _ _ _ (BOrientation.oriented V d)
      (BOrientation.oriented V (b x))
    rw [s,one_smul] at t
    exact t.symm
  have ha : LocalChoice V a := by
    apply localChoiceOfFrames
    intro x
    obtain ⟨c,_,hx⟩ := B.covers x
    choose d hd using fun y : c.baseSet => lifts y.val _ (c.section_proj y)
    refine ⟨c.baseSet,c.isOpen_baseSet,hx,d,?_,fun y => eq _ _ (c.section_proj y) _ (hd y)⟩
    intro v
    have hs : Continuous c.section :=
      continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
        (continuous_id.prodMk continuous_const))
    apply (D.cont.comp (hs.prodMk (continuous_const (y := e v)))).congr
    intro y
    exact (hd y (e v)).trans (by rw [ContinuousLinearEquiv.symm_apply_apply])
  let O := BundleOrientation.canonical V
  obtain ⟨_,t,ht⟩ := BundleOrientation.orientation V O a ha
  refine ⟨⟨V,g,O,t⟩,⟨B,hB,D,?_⟩,rfl⟩
  intro q
  obtain ⟨d,hd⟩ := lifts _ q rfl
  refine ⟨d,?_,hd⟩
  change Oriented ℤ d 1 ((O.fiber _).symm (t.hom.app _ (1 : ℤ)))
  rw [ht,LinearEquiv.symm_apply_apply,eq _ _ rfl d hd]
  exact BOrientation.oriented V _

lemma orthogonalHausdorff (n : ℕ) : T2Space (Frames.GeneralLinear ℝ n) := by
  have h : Topology.IsEmbedding (fun g : Frames.GeneralLinear ℝ n =>
      LinearMap.toMatrix' g.toLinearMap) :=
    ⟨⟨rfl⟩,fun _ _ he => LinearEquiv.toLinearMap_injective (LinearMap.toMatrix'.injective he)⟩
  exact h.t2Space

lemma modelOfPrincipal (B : PrincipalBundle (SO n) X P) (hB : NumerablePrincipal B) :
    ∃ (U : Plane X) (M : Model U n P), M.B = B := by
  let := FrameEquivalence.model_group (FrameEquivalence.orthoModel ℝ n)
  let φ := (Reductions.special ℝ n).subtype
  obtain ⟨A⟩ := Change.extension B φ continuous_subtype_val
  obtain ⟨a,ha,ea⟩ := Change.unitMap B φ A
  obtain ⟨V,m,hm,⟨D⟩⟩ := ((FrameEquivalence.frameEquivalence ℝ).1 n).2.1 A.bundle
  cases m with
  | none => contradiction
  | some g =>
    let E : FrameEquivalence.Link (standardSO n) B V (some g) := {
      rank := D.rank
      ev := fun p => D.ev (a p)
      cont := D.cont.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd)
      act := fun p k v => by rw [ea,D.act]; rfl
      linear := fun x p hp => D.linear x (a p) (by rw [ha,A.proj,hp]) }
    obtain ⟨U,M,hM⟩ := orientLink B hB V g E
    exact ⟨U,M,hM⟩

theorem universal_conditional : universalType := by
  intro n _
  let := orthogonalHausdorff n
  let := FrameEquivalence.model_group (FrameEquivalence.orthoModel ℝ n)
  obtain ⟨_,_,_,hb,_,_,_,B,_,_,hB⟩ := joinChart (SO n)
  obtain ⟨U,M,_⟩ := modelOfPrincipal B hB
  exact ⟨BG (SO n),inferInstance,hb,U,EG (SO n),inferInstance,API.contractibleJoin _,⟨M⟩⟩

section First
variable {A : Plane X} (M : Model A (n+1) P)

def firstVector : C(P,Sph A) := by
  let v : Frames.Std ℝ (n+1) := Fin.cons (1 : ℝ) (0 : Fin n → ℝ)
  let f := fun p => M.link.ev p v
  have h : Continuous f := M.link.cont.comp (continuous_id.prodMk continuous_const)
  have hv : Frames.pairing v v = 1 := by
    simp [Frames.pairing,v,Fin.sum_univ_succ]
  have hu (p : P) : A.g.inner (f p).1 (f p).2 (f p).2 = 1 := by
    obtain ⟨b,hb,hg⟩ := M.link.linear _ p rfl
    unfold f
    rw [hb]
    exact (hg v v).trans hv
  exact ⟨fun p => ⟨⟨f p,(hu p).le⟩,hu p⟩,(h.subtype_mk _).subtype_mk _⟩

lemma firstVector_over (p : P) : j A (firstVector M p) = M.B.proj p :=
  M.link.base _ _

lemma firstVector_eq (p : P) (r : ℝ) :
    M.link.ev p (Fin.cons r (0 : Fin n → ℝ)) =
      (⟨j A (firstVector M p),r • (firstVector M p).val.val.2⟩ : A.V.Total) := by
  let v : Frames.Std ℝ (n+1) := Fin.cons (1 : ℝ) (0 : Fin n → ℝ)
  have he : Fin.cons r (0 : Fin n → ℝ) = r • v := by
    funext i
    cases i using Fin.cases <;> simp [v]
  obtain ⟨b,hb,_⟩ := M.link.linear _ p rfl
  change M.link.ev p _ = ⟨(M.link.ev p v).1,r • (M.link.ev p v).2⟩
  rw [he,hb,hb,map_smul]

end First

open Bundles.Reductions

lemma transitive (hn : 0 < n) (v : Frames.Std ℝ (n+1)) (hv : Frames.pairing v v = 1) :
    ∃ g : SO (n+1), g.val.val (Fin.cons (1 : ℝ) (0 : Fin n → ℝ)) = v := by
  let t : Stiefel ℝ 1 (n+1) := ⟨fun _ => v,fun i j => by rw [hv,ite_eq_left (Subsingleton.elim i j)]⟩
  obtain ⟨g,hg⟩ := Reductions.extend (Nat.succ_pos n) t
  let i := (⟨0,hn⟩ : Fin n).succ
  obtain ⟨e,d,he,hd,ed⟩ := determinantTheorem ℝ (n+1) i
  let z : UnitScalars ℝ := ⟨det g,det_unit g⟩
  have dz : det (d z) = det g := by
    rw [← he,← ed,e.apply_symm_apply]
  have mem : g * d z ∈ special ℝ (n+1) := by
    change LinearEquiv.det (g.val * (d z).val) = 1
    apply Units.ext
    change det (g * d z) = 1
    rw [det_mul,dz]
    simpa using det_unit g
  let u : Frames.Std ℝ (n+1) := Fin.cons 1 (0 : Fin n → ℝ)
  have fixed : (d z).val u = u := by
    funext j
    rw [hd]
    split
    · subst j
      change z.val * (0 : ℝ) = 0
      rw [mul_zero]
    · rw [one_mul]
  have eu : u = Pi.single ((0 : Fin 1).castLE (Nat.succ_pos n)) 1 := by
    funext j
    change u j = (Pi.single (0 : Fin (n+1)) 1 : Fin (n+1) → ℝ) j
    cases j using Fin.cases <;> simp [u]
  refine ⟨⟨g*d z,mem⟩,?_⟩
  change g.val ((d z).val u) = v
  rw [fixed,eu]
  exact hg 0

lemma firstVector_surjective {A : Plane X} (M : Model A (n+1) P) (hn : 0 < n) :
    Function.Surjective (firstVector M) := by
  intro z
  obtain ⟨p,hp⟩ := FrameEquivalence.point M.B (j A z)
  obtain ⟨b,hb,hg⟩ := M.link.linear _ p hp
  let v := b.symm z.val.val.2
  have eq : b v = z.val.val.2 := b.apply_symm_apply _
  have hv : Frames.pairing v v = 1 := by
    have h := hg v v
    rw [eq] at h
    exact h.symm.trans z.property
  obtain ⟨g,h⟩ := transitive hn v hv
  refine ⟨M.B.action.act p g,Subtype.ext (Subtype.ext ?_)⟩
  change M.link.ev (M.B.action.act p g) (Fin.cons (1 : ℝ) (0 : Fin n → ℝ)) = z.val.val
  rw [M.link.act,hb]
  exact congrArg (fun w => (⟨j A z,b w⟩ : A.V.Total)) h |>.trans
    (congrArg (fun w => (⟨j A z,w⟩ : A.V.Total)) eq)
end JointTopology.SphereRank
end

noncomputable section
namespace JointTopology.SphereRank
open Bundles Bundles.Frames Bundles.Reductions Specs.Geo0702.Core.Principal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]

abbrev Vec (n : ℕ) := Std ℝ n
def axis (n : ℕ) : Vec (n+1) := Fin.cons 1 (0 : Vec n)
def cut (n : ℕ) : Vec (n+1) ≃ₗ[ℝ] ℝ × Vec n where
  toFun v := (v 0, fun i => v i.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv v := by ext i; cases i using Fin.cases <;> simp
  right_inv z := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pair_cons (a b : ℝ) (x y : Vec n) :
    pairing (Fin.cons a x) (Fin.cons b y) = a*b + pairing x y := by
  simp [pairing,Fin.sum_univ_succ]

lemma axis_pair (v : Vec (n+1)) : pairing (axis n) v = v 0 := by
  simp [pairing,axis,Fin.sum_univ_succ]

lemma cut_cons (r : ℝ) (v : Vec n) : cut n (Fin.cons r v) = (r,v) := by
  exact (cut n).apply_symm_apply (r,v)

def blockLin (b : ℝ ≃ₗ[ℝ] ℝ) (d : GeneralLinear ℝ n) : GeneralLinear ℝ (n+1) :=
  ((cut n).trans (b.prodCongr d)).trans (cut n).symm

lemma block_det (b : ℝ ≃ₗ[ℝ] ℝ) (d : GeneralLinear ℝ n) :
    (LinearEquiv.det (blockLin b d)).val =
      LinearMap.det b.toLinearMap * LinearMap.det d.toLinearMap := by
  rw [show LinearEquiv.det (blockLin b d) = LinearEquiv.det (b.prodCongr d) from
    LinearEquiv.det_conj _ (cut n).symm, LinearEquiv.coe_det]
  exact LinearMap.det_prodMap _ _

lemma block_apply (b : ℝ ≃ₗ[ℝ] ℝ) (d : GeneralLinear ℝ n) (r : ℝ) (v : Vec n) :
    blockLin b d (Fin.cons r v) = Fin.cons (b r) (d v) := by
  unfold blockLin
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,cut_cons]
  rfl

lemma cons_induction {Q : Vec (n+1) → Prop} (w : Vec (n+1))
    (h : ∀ r (v : Vec n), Q (Fin.cons r v)) : Q w := by
  exact (cut n).symm_apply_apply w ▸ (show Q ((cut n).symm ((cut n) w)) from h _ _)

/-- Extend a positive orthogonal change of coordinates by the identity on the first axis. -/
def block (d : SO n) : SO (n+1) :=
  ⟨⟨blockLin (LinearEquiv.refl ℝ ℝ) d.val.val,by
    intro x y
    induction x using cons_induction with
    | h r v =>
      induction y using cons_induction with
      | h s w =>
        rw [block_apply,block_apply,pair_cons,pair_cons,d.val.property]
        rfl⟩,by
    change LinearEquiv.det (blockLin _ d.val.val) = 1
    apply Units.ext
    rw [block_det,show (LinearEquiv.refl ℝ ℝ).toLinearMap = LinearMap.id from rfl,
      LinearMap.det_id,one_mul,← LinearEquiv.coe_det,show LinearEquiv.det d.val.val = 1 from d.property]⟩

lemma block_eq (d : SO n) (r : ℝ) (v : Vec n) :
    (block d).val.val (Fin.cons r v) = Fin.cons r (d.val.val v) :=
  block_apply (LinearEquiv.refl ℝ ℝ) _ _ _

lemma block_axis (d : SO n) : (block d).val.val (axis n) = axis n := by
  rw [axis,block_eq,map_zero]

lemma block_faithful : Function.Injective (@block n) := by
  intro g h e
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  have t := congrArg (fun k : SO (n+1) => k.val.val (Fin.cons 0 v)) e
  rw [block_eq,block_eq] at t
  exact congrArg Prod.snd ((cut_cons _ _).symm.trans ((congrArg (cut n) t).trans (cut_cons _ _)))

def blockHom (n : ℕ) : SO n →* SO (n+1) where
  toFun := block
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    induction x using cons_induction with
    | h r v => rw [block_eq]; rfl
  map_mul' g h := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change (block (g*h)).val.val x = (block g).val.val ((block h).val.val x)
    induction x using cons_induction with
    | h r v => rw [block_eq,block_eq,block_eq]; rfl

/-- An orthogonal change fixing the first axis pointwise preserves its complement.
The determinant of its restriction is the determinant of the full change. -/
lemma stabilizer (g : SO (n+1)) (hg : g.val.val (axis n) = axis n) :
    ∃ d : SO n, block d = g := by
  let f : Vec n →ₗ[ℝ] Vec n :=
    (LinearMap.snd ℝ ℝ (Vec n)).comp ((cut n).toLinearMap.comp
      (g.val.val.toLinearMap.comp ((cut n).symm.toLinearMap.comp (LinearMap.inr ℝ ℝ (Vec n)))))
  have tail (v : Vec n) : g.val.val (Fin.cons 0 v) = Fin.cons 0 (f v) := by
    apply (cut n).injective
    rw [cut_cons]
    refine Prod.ext ?_ rfl
    have t := g.val.property (axis n) (Fin.cons 0 v)
    rw [hg,axis_pair,axis_pair] at t
    exact t
  have inj : Function.Injective f := by
    intro v w e
    have a := g.val.val.injective ((tail v).trans (by rw [e,← tail]))
    funext i
    simpa using congrFun a i.succ
  let d := LinearEquiv.ofBijective f ((LinearMap.injective_iff_surjective (f := f)).mp inj |>
    fun hs => ⟨inj,hs⟩)
  have he : g.val.val = blockLin (LinearEquiv.refl ℝ ℝ) d := by
    apply LinearEquiv.ext
    intro x
    induction x using cons_induction with
    | h r v =>
      rw [block_apply]
      have eq (w : Vec n) : Fin.cons r w = r • axis n + Fin.cons 0 w := by
        funext i
        cases i using Fin.cases <;> simp [axis]
      change _ = (Fin.cons r (f v) : Vec (n+1))
      rw [eq,eq (f v),map_add,map_smul,hg,tail]
  have hd : d ∈ isometryGroup ℝ n := by
    intro v w
    have t := g.val.property (Fin.cons 0 v) (Fin.cons 0 w)
    rw [tail,tail,pair_cons,pair_cons] at t
    exact add_left_cancel t
  have hd' : (⟨d,hd⟩ : isometryGroup ℝ n) ∈ special ℝ n := by
    have t : LinearEquiv.det g.val.val = 1 := g.property
    rw [he] at t
    have a := congrArg Units.val t
    rw [block_det,show (LinearEquiv.refl ℝ ℝ).toLinearMap = LinearMap.id from rfl,
      LinearMap.det_id,one_mul] at a
    exact (show LinearEquiv.det d = 1 from Units.ext (by rw [LinearEquiv.coe_det]; exact a))
  exact ⟨⟨⟨d,hd⟩,hd'⟩,Subtype.ext (Subtype.ext he.symm)⟩

lemma contSO {k : ℕ} {d : X → SO k} :
    Continuous d ↔ ∀ v, Continuous fun x => (d x).val.val v := by
  constructor
  · intro h v
    exact gl_eval (continuous_subtype_val.comp (continuous_subtype_val.comp h)) continuous_const
  · intro h
    exact continuous_induced_rng.mpr (continuous_induced_rng.mpr (gl_cont h))

lemma block_cont : Continuous (@block n) := by
  apply contSO.mpr
  intro x
  induction x using cons_induction with
  | h r v =>
    simp_rw [block_eq]
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact (continuous_apply j).comp ((contSO.mp (continuous_id' (X := SO n))) v)

lemma block_detect {f : X → SO n} (h : Continuous (fun x => block (f x))) : Continuous f := by
  apply contSO.mpr
  intro v
  have hv := contSO.mp h (Fin.cons 0 v)
  simp_rw [block_eq] at hv
  apply continuous_pi
  intro i
  simpa [Function.comp_def] using (continuous_apply i.succ).comp hv

open FrameEquivalence.Construction
variable {A : Plane X} (M : Model A (n+1) P)

def lowerAction : RightAction (SO n) P where
  act p g := M.B.action.act p (block g)
  act_one p := by
    change M.B.action.act p (blockHom n 1) = _
    rw [map_one,M.B.action.act_one]
  act_mul p g h := by
    change _ = M.B.action.act p (blockHom n (g*h))
    rw [map_mul,M.B.action.act_mul]; rfl

lemma lower_over (p : P) (g : SO n) :
    firstVector M ((lowerAction M).act p g) = firstVector M p := by
  apply Subtype.ext
  apply Subtype.ext
  change M.link.ev (M.B.action.act p (block g)) (axis n) = _
  rw [M.link.act]
  exact congrArg (M.link.ev p) (block_axis g)

lemma lower_cont : Continuous (fun z : P × SO n => (lowerAction M).act z.1 z.2) :=
  M.B.continuous_action.comp (continuous_fst.prodMk (block_cont.comp continuous_snd))

lemma same_base {p q : P} (h : firstVector M p = firstVector M q) :
    M.B.proj p = M.B.proj q := by rw [← firstVector_over M,← firstVector_over M,h]

lemma lower_delta (p q : P) (h : firstVector M p = firstVector M q) :
    ∃ k, block k = delta M.B p q := by
  apply stabilizer
  apply M.link.inj p
  have e := M.link.act p (delta M.B p q) (axis n)
  rw [act M.B p q (same_base M h)] at e
  exact e.symm.trans (congrArg (fun z : Sph A => z.val.val) h.symm)

/-- A local choice of a frame beginning with the given vector trivializes
the smaller principal bundle. Recover the lower block continuously from the division map. -/
def lowerChart {U : Set (Sph A)} (ho : IsOpen U) (s : C(U,P))
    (hs : ∀ z, firstVector M (s z) = z.val) :
    PrincipalChart (firstVector M) (lowerAction M) := by
  let T := firstVector M ⁻¹' U
  let x : T → U := fun p => ⟨firstVector M p.val,p.property⟩
  have hx : Continuous x := ((firstVector M).continuous.comp continuous_subtype_val).subtype_mk _
  choose k hk using fun p : T => lower_delta M (s (x p)) p.val (hs (x p))
  have hc : Continuous k := by
    apply block_detect
    simp_rw [hk]
    exact deltaCont M.B _ _ (s.continuous.comp hx) continuous_subtype_val
      (fun p => same_base M (hs (x p)))
  let y : U × SO n → T := fun z => ⟨(lowerAction M).act (s z.1) z.2,
    show firstVector M _ ∈ U by rw [lower_over,hs]; exact z.1.property⟩
  have hy : Continuous y := ((lower_cont M).comp
    ((s.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  have ey (p : T) : (lowerAction M).act (s (x p)) (k p) = p.val := by
    change M.B.action.act _ (block (k p)) = _
    rw [hk,act M.B _ _ (same_base M (hs (x p)))]
  have mul (p : T) (g : SO n) (hp : firstVector M ((lowerAction M).act p.val g) ∈ U) :
      k ⟨(lowerAction M).act p.val g,hp⟩ = k p * g := by
    apply block_faithful
    rw [hk]
    apply uniq
    have e : x ⟨(lowerAction M).act p.val g,hp⟩ = x p := Subtype.ext (lower_over M p.val g)
    rw [e]
    exact ((lowerAction M).act_mul _ _ _).symm.trans (congrArg (fun w => (lowerAction M).act w g) (ey p))
  refine ⟨U,ho,⟨⟨fun p => (x p,k p),y,fun p => Subtype.ext (ey p),?_⟩,
    hx.prodMk hc,hy⟩,fun _ => rfl,mul⟩
  intro z
  have e : x (y z) = z.1 := Subtype.ext ((lower_over M _ _).trans (hs z.1))
  refine Prod.ext e (block_faithful ?_)
  change block (k (y z)) = block z.2
  rw [hk,e]
  exact uniq M.B _ _ _ rfl

open Submodule
open scoped InnerProductSpace RealInnerProductSpace
abbrev UnitVec (k : ℕ) := {v : Vec k // pairing v v = 1}
abbrev Eu (k : ℕ) := EuclideanSpace ℝ (Fin k)

def mirror (x : Eu n) : isometryGroup ℝ n :=
  let e := (eu ℝ n).toLinearEquiv
  let d := (ℝ ∙ x)ᗮ.reflection
  ⟨(e.trans d.toLinearEquiv).trans e.symm,by
    intro v w
    rw [← eu_inner,← eu_inner]
    change inner ℝ (eu ℝ n ((eu ℝ n).symm (d (eu ℝ n v))))
      (eu ℝ n ((eu ℝ n).symm (d (eu ℝ n w)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,
      d.inner_map_map]⟩

lemma mirror_det {x : Eu n} (hx : x ≠ 0) : det (mirror x) = -1 := by
  unfold det
  rw [show LinearEquiv.det (mirror x).val = LinearEquiv.det (ℝ ∙ x)ᗮ.reflection.toLinearEquiv
    from LinearEquiv.det_conj _ (eu ℝ n).symm.toLinearEquiv,LinearEquiv.coe_det]
  change LinearMap.det (ℝ ∙ x)ᗮ.reflection.toLinearMap = _
  rw [Submodule.det_reflection,Submodule.orthogonal_orthogonal,
    finrank_span_singleton hx,pow_one]

lemma mirror_cont {x : X → Eu n} (hx : Continuous x) (h : ∀ z, x z ≠ 0) :
    Continuous (fun z => mirror (x z)) := by
  apply continuous_induced_rng.mpr
  apply gl_cont
  intro v
  change Continuous fun z => (eu ℝ n).symm ((ℝ ∙ x z)ᗮ.reflection (eu ℝ n v))
  apply (eu ℝ n).symm.continuous.comp
  simp_rw [reflection_orthogonal_apply,reflection_singleton_apply]
  have hd := (hx.inner (continuous_const (y := eu ℝ n v))).div
    (hx.norm.pow 2) (fun z => pow_ne_zero _ (norm_ne_zero_iff.mpr (h z)))
  simp only [RCLike.ofReal_real_eq_id, id_eq,two_smul]
  exact ((hd.smul hx |>.add (hd.smul hx)).sub continuous_const).neg

def patch (x : UnitVec n) : Set (UnitVec n) :=
  {y | -eu ℝ n x.val - eu ℝ n y.val ≠ 0}

lemma patchCover (n : ℕ) : NumerableCover (@patch n) := by
  apply paracompactNumerable
  · intro x
    exact isOpen_ne_fun (continuous_const.sub ((eu ℝ n).continuous.comp continuous_subtype_val))
      continuous_const
  · intro x
    refine ⟨x,?_⟩
    intro h
    have a := sub_eq_zero.mp h
    have b := (eu ℝ n).injective ((map_neg (eu ℝ n) x.val).trans a)
    have t : x.val = 0 := by
      funext i
      have e := congrFun b i
      simp only [Pi.neg_apply] at e
      change x.val i = 0
      linarith
    have r := x.property
    simp [t,pairing] at r

/-- On the sphere with the antipode of x removed, reflect x to −x and
then reflect −x to y. Both reflections have determinant −1. -/
lemma rotations (hn : 0 < n) (x : UnitVec (n+1)) :
    ∃ d : C(↥(patch x),SO (n+1)), ∀ y, (d y).val.val (axis n) = y.val.val := by
  obtain ⟨g,hg⟩ := transitive hn x.val x.property
  let e := eu ℝ (n+1)
  let v := e x.val
  let u := fun y : patch x => -v - e y.val.val
  have hu : Continuous u := continuous_const.sub (e.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val))
  have hv : v ≠ 0 := by
    have t : inner ℝ v v = 1 := (eu_inner _ _).trans x.property
    intro h
    simp [h] at t
  let d := fun y : patch x => mirror (u y) * mirror v * g.val
  have hd (y) : d y ∈ special ℝ (n+1) := by
    change LinearEquiv.det (d y).val = 1
    apply Units.ext
    change det (d y) = 1
    have eg : det g.val = 1 := congrArg Units.val (show LinearEquiv.det g.val.val = 1 from g.property)
    rw [show d y = _ from rfl,det_mul,det_mul,mirror_det (show u y ≠ 0 from y.property),
      mirror_det hv,eg]
    norm_num
  let := FrameEquivalence.model_group (FrameEquivalence.orthoModel ℝ (n+1))
  have hc : Continuous d :=
    ((mirror_cont hu (fun y => y.property)).mul continuous_const).mul continuous_const
  refine ⟨⟨fun y => ⟨d y,hd y⟩,hc.subtype_mk _⟩,?_⟩
  intro y
  have h : ‖-v‖ = ‖e y.val.val‖ := by
    rw [norm_neg]
    have z : inner ℝ v v = inner ℝ (e y.val.val) (e y.val.val) :=
      ((eu_inner _ _).trans x.property).trans ((eu_inner _ _).trans y.val.property).symm
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at z
    nlinarith [norm_nonneg v,norm_nonneg (e y.val.val)]
  change (mirror (u y)).val ((mirror v).val (g.val.val (axis n))) = _
  rw [show g.val.val (axis n) = x.val from hg]
  change e.symm ((ℝ ∙ u y)ᗮ.reflection (e (e.symm ((ℝ ∙ v)ᗮ.reflection v)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,reflection_orthogonalComplement_singleton_eq_neg,
    reflection_sub h,ContinuousLinearEquiv.symm_apply_apply]

lemma link_inverse {k : ℕ} (N : Model A k P) {Z : Type} [TopologicalSpace Z]
    (x : Z → X) (hx : Continuous x) (p : Z → P) (hp : Continuous p)
    (b : ∀ z, Vec k ≃ₗ[ℝ] A.V.E (x z))
    (hb : ∀ z v, N.link.ev (p z) v = ⟨x z,b z v⟩)
    (v : ∀ z, A.V.E (x z)) (hv : Continuous (fun z => (⟨x z,v z⟩ : A.V.Total))) :
    Continuous (fun z => (b z).symm (v z)) := by
  have r := N.link.rank
  subst k
  apply FrameEquivalence.inverse_cont x hx b _ v hv
  intro w
  exact (N.link.cont.comp (hp.prodMk continuous_const)).congr (fun z => hb z w)

lemma localCoordinates (c : PrincipalChart M.B.proj M.B.action) :
    let U := j A ⁻¹' c.baseSet
    ∃ (s : C(↥U,P)) (f : C(↥U,UnitVec (n+1))),
      ∀ y, M.link.ev (s y) (f y).val = y.val.val.val := by
  let U := j A ⁻¹' c.baseSet
  let x : U → X := fun y => j A y.val
  have hx : Continuous x := (j A).continuous.comp continuous_subtype_val
  let q : U → c.baseSet := fun y => ⟨x y,y.property⟩
  let s : C(U,P) := ⟨fun y => c.section (q y),FrameEquivalence.section_cont (B := M.B)
    c q (hx.subtype_mk _)⟩
  choose b hb hg using fun y : U => M.link.linear (x y) (s y) (c.section_proj (q y))
  let v : ∀ y : U, A.V.E (x y) := fun y => y.val.val.val.2
  have hv : Continuous (fun z => (⟨x z,v z⟩ : A.V.Total)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hf := link_inverse M x hx s s.continuous b hb v hv
  have h (y : U) : pairing ((b y).symm (v y)) ((b y).symm (v y)) = 1 := by
    have t := hg y ((b y).symm (v y)) ((b y).symm (v y))
    rw [LinearEquiv.apply_symm_apply] at t
    exact t.symm.trans y.val.property
  refine ⟨s,⟨fun y => ⟨_,h y⟩,hf.subtype_mk _⟩,?_⟩
  intro y
  change M.link.ev (s y) ((b y).symm (v y)) = _
  rw [hb,LinearEquiv.apply_symm_apply]
  rfl

/-- Pull back the numerable frame cover, refine each domain by sphere
patches in its own coordinates and combine the subordinate partitions. -/
lemma lowerCover (hn : 0 < n) :
    NumerableBy (fun U => ∃ c : PrincipalChart (firstVector M) (lowerAction M), c.baseSet = U) := by
  obtain ⟨ι,U,hU,hc⟩ := M.num
  choose c ec using hc
  let T : ι → Set (Sph A) := fun i => j A ⁻¹' (c i).baseSet
  have ht : NumerableCover T := by
    have eq : T = fun i => j A ⁻¹' U i := by funext i; simp only [T,ec]
    rw [eq]
    exact pullNumerable hU _ (j A).continuous
  choose s f hf using fun i => localCoordinates M (c i)
  let V : ∀ i, UnitVec (n+1) → Set (T i) := fun i v => f i ⁻¹' patch v
  have hv (i) : NumerableCover (V i) := pullNumerable (patchCover _) _ (f i).continuous
  choose σ hσ using fun i => (hv i).2.2
  obtain ⟨ho,hcov,ρ,hρ⟩ := ht
  obtain ⟨τ,hτ,_⟩ := chartPartition ρ ho hρ V σ hσ
  let W := fun l : Σ _ : ι, UnitVec (n+1) => Subtype.val '' V l.1 l.2
  have hw (l) : IsOpen (W l) := (ho l.1).isOpenMap_subtype_val _ ((hv l.1).1 l.2)
  refine ⟨_,W,⟨hw,?_,τ,hτ⟩,?_⟩
  · intro y
    obtain ⟨i,hi⟩ := hcov y
    obtain ⟨v,hv⟩ := (hv i).2.1 ⟨y,hi⟩
    exact ⟨⟨i,v⟩,⟨y,hi⟩,hv,rfl⟩
  · rintro ⟨i,v⟩
    let L := W ⟨i,v⟩
    have inside (z : L) : z.val ∈ T i := by
      obtain ⟨y,_,e⟩ := z.property
      exact e ▸ y.property
    let y : L → T i := fun z => ⟨z.val,inside z⟩
    have hy : Continuous y := continuous_subtype_val.subtype_mk _
    have valid (z : L) : f i (y z) ∈ patch v := by
      obtain ⟨w,hw,e⟩ := z.property
      have k : y z = w := Subtype.ext e.symm
      rw [k]; exact hw
    let u : L → patch v := fun z => ⟨_,valid z⟩
    have hu : Continuous u := ((f i).continuous.comp hy).subtype_mk _
    obtain ⟨d,hd⟩ := rotations hn v
    let p : C(L,P) := ⟨fun z => M.B.action.act (s i (y z)) (d (u z)),
      M.B.continuous_action.comp (((s i).continuous.comp hy).prodMk (d.continuous.comp hu))⟩
    have hp (z : L) : firstVector M (p z) = z.val := by
      apply Subtype.ext
      apply Subtype.ext
      change M.link.ev (M.B.action.act _ _) (axis n) = _
      rw [M.link.act]
      exact (congrArg (M.link.ev (s i (y z))) (hd (u z))).trans (hf i (y z))
    exact ⟨lowerChart M (hw ⟨i,v⟩) p hp,rfl⟩

lemma lowerPrincipal (hn : 0 < n) :
    ∃ B : PrincipalBundle (SO n) (Sph A) P, NumerablePrincipal B ∧
      B.proj = firstVector M ∧ B.action = lowerAction M := by
  let := FrameEquivalence.model_group (FrameEquivalence.orthoModel ℝ n)
  have H := lowerCover M hn
  obtain ⟨ι,U,hU,hc⟩ := H
  refine ⟨⟨inferInstance,firstVector M,(firstVector M).continuous,lowerAction M,lower_cont M,
    lower_over M,Set.univ,?_⟩,⟨ι,U,hU,hc⟩,rfl,rfl⟩
  intro x
  obtain ⟨i,hi⟩ := hU.2.1 x
  obtain ⟨c,e⟩ := hc i
  exact ⟨c,Set.mem_univ _,e.symm ▸ hi⟩

variable {D : Plane (Sph A)} (N : Model D n P)

def Adjacent : Prop := N.B.proj = firstVector M ∧ N.B.action = lowerAction M

lemma Adjacent.over {M : Model A (n+1) P} {N : Model D n P} (h : Adjacent M N) (p : P) :
    j A (N.B.proj p) = M.B.proj p := by rw [h.1,firstVector_over]

abbrev SplitMaps (A : Plane X) (D : Plane (Sph A)) :=
  ∀ z : Sph A, (D.V.E z × Vec 1) ≃ₗ[ℝ] A.V.E (j A z)

def Matches (E : SplitMaps A D) : Prop :=
  ∀ p (r : ℝ) (v : Vec n),
    let w := N.link.ev p v
    (⟨j A w.1,E w.1 (w.2,fun _ => r)⟩ : A.V.Total) =
      M.link.ev p (Fin.cons r v)

def lineCoord : Vec 1 ≃ₗ[ℝ] ℝ where
  toFun v := v 0
  invFun r := fun _ => r
  left_inv v := by funext i; rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def joinCoord (n : ℕ) : (Vec n × Vec 1) ≃ₗ[ℝ] Vec (n+1) :=
  ((LinearEquiv.prodComm ℝ _ _).trans
    (lineCoord.prodCongr (LinearEquiv.refl ℝ (Vec n)))).trans (cut n).symm

/-- Choose a frame over each sphere point. Block equivariance makes
the resulting linear identification agree with every frame over that point. -/
lemma matchingMaps (h : Adjacent M N) : ∃ E : SplitMaps A D, Matches M N E := by
  choose p hp using FrameEquivalence.point N.B
  choose a ha _ using fun z => M.link.linear (j A z) (p z)
    ((h.over _).symm.trans (congrArg (j A) (hp z)))
  choose b hb _ using fun z => N.link.linear z (p z) (hp z)
  let E : SplitMaps A D := fun z =>
    (((b z).symm.prodCongr (LinearEquiv.refl ℝ (Vec 1))).trans
      (joinCoord n)).trans (a z)
  have base (z : Sph A) (r : ℝ) (v : Vec n) :
      (⟨j A z,E z (b z v,fun _ => r)⟩ : A.V.Total) = M.link.ev (p z) (Fin.cons r v) := by
    rw [ha]
    change (⟨j A z,a z (Fin.cons r ((b z).symm (b z v)))⟩ : A.V.Total) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨E,?_⟩
  intro q r v
  obtain ⟨g,e,_⟩ := API.uniqueAction N.B (p (N.B.proj q)) q (hp _)
  have ee : q = M.B.action.act (p (N.B.proj q)) (block g) := by
    rw [h.2] at e
    exact e.symm
  have en : N.link.ev q v = N.link.ev (p (N.B.proj q)) (g.val.val v) :=
    (congrArg (fun t => N.link.ev t v) e.symm).trans (N.link.act _ _ _)
  dsimp only
  rw [en,hb]
  refine (base _ _ _).trans ?_
  have t := M.link.act (p (N.B.proj q)) (block g) (Fin.cons r v)
  rw [← ee] at t
  exact (congrArg (M.link.ev _) (block_eq g r v).symm).trans t.symm

lemma coord_formula {E : SplitMaps A D} (hE : Matches M N E)
    {z : Sph A} {p : P} (a : Vec (n+1) ≃ₗ[ℝ] A.V.E (j A z))
    (ha : ∀ u, M.link.ev p u = ⟨j A z,a u⟩) (b : Vec n ≃ₗ[ℝ] D.V.E z)
    (hb : ∀ v, N.link.ev p v = ⟨z,b v⟩) (r : ℝ) (v : Vec n) :
    E z (b v,fun _ => r) = a (Fin.cons r v) := by
  have t := hE p r v
  dsimp only at t
  rw [hb,ha] at t
  exact Bundle.TotalSpace.mk_inj.mp t

lemma localSectionTest {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]
    (x : Z → Sph A) (hx : Continuous x) (f : Z → Y)
    (hf : ∀ (U : Set Z) (p : C(↥U,P)), (∀ z, N.B.proj (p z) = x z.val) →
      Continuous (fun z : U => f z.val)) : Continuous f := by
  apply FrameEquivalence.localCont
  intro z
  obtain ⟨c,_,hz⟩ := N.B.covers (x z)
  let U := x ⁻¹' c.baseSet
  let y : U → c.baseSet := fun w => ⟨x w.val,w.property⟩
  have hy : Continuous y := (hx.comp continuous_subtype_val).subtype_mk _
  exact ⟨U,c.isOpen_baseSet.preimage hx,hz,hf U
    ⟨fun w => c.section (y w),FrameEquivalence.section_cont (B := N.B) c _ hy⟩
    (fun w => c.section_proj (y w))⟩

/-- Use local sections to compute both directions of the fiberwise map
in continuous coordinates, independently of the original pointwise choices. -/
lemma matchingIso (h : Adjacent M N) {E : SplitMaps A D} (he : Matches M N E) :
    ∃ F : (D.V.sum (L A)).Iso (A.V.pullback (j A)), ∀ z, F.equiv z = E z := by
  refine ⟨⟨E,?_,?_⟩,fun _ => rfl⟩
  · let Z := (D.V.sum (L A)).Total
    let x : Z → Sph A := fun z => z.1
    have hx : Continuous x := FiberBundle.continuous_proj _ _
    have diag := (FiberBundle.Prod.isInducing_diag D.V.F D.V.E (L A).F (L A).E).continuous
    have hw : Continuous (fun z : Z => (⟨z.1,z.2.1⟩ : D.V.Total)) := diag.fst
    have hr : Continuous (fun z : Z => z.2.2 0) :=
      (continuous_apply (0 : Fin 1)).comp
        (((Bundle.Trivial.homeomorphProd (Sph A) (Vec 1)).continuous.comp diag.snd).snd)
    apply Operations.into A.V (j A) hx
    apply localSectionTest N x hx
    intro U p hp
    choose b hb _ using fun y : U => N.link.linear _ (p y) (hp y)
    have ht := link_inverse N (fun y : U => x y.val) (hx.comp continuous_subtype_val) p
      p.continuous b hb (fun y => y.val.2.1) (hw.comp continuous_subtype_val)
    let t : U → Vec (n+1) := fun y => Fin.cons (y.val.2.2 0) ((b y).symm y.val.2.1)
    have hc : Continuous t := by
      apply continuous_pi
      intro i
      cases i using Fin.cases with
      | zero => exact hr.comp continuous_subtype_val
      | succ i => exact (continuous_apply i).comp ht
    apply (M.link.cont.comp (p.continuous.prodMk hc)).congr
    intro y
    have e := he (p y) (y.val.2.2 0) ((b y).symm y.val.2.1)
    dsimp only at e
    rw [hb,LinearEquiv.apply_symm_apply] at e
    have er : (fun _ : Fin 1 => y.val.2.2 0) = y.val.2.2 := by
      funext i
      rw [Subsingleton.elim i 0]
    rw [er] at e
    exact e.symm
  · let Z := (A.V.pullback (j A)).Total
    let x : Z → Sph A := fun z => z.1
    have hx : Continuous x := Operations.base_cont A.V (j A)
    apply localSectionTest N x hx
    intro U p hp
    choose b hb _ using fun y : U => N.link.linear _ (p y) (hp y)
    choose a ha _ using fun y : U => M.link.linear (j A (x y.val)) (p y)
      ((h.over _).symm.trans (congrArg (j A) (hp y)))
    let t : U → Vec (n+1) := fun y => (a y).symm y.val.2
    have ht : Continuous t := link_inverse M (fun y : U => j A (x y.val))
      ((j A).continuous.comp (hx.comp continuous_subtype_val)) p p.continuous a ha
      (fun y => y.val.2) ((Operations.lift_cont A.V (j A)).comp continuous_subtype_val)
    let v := fun y : U => (cut n (t y)).2
    let r := fun y : U => (cut n (t y)).1
    have hv : Continuous v := continuous_pi fun i => (continuous_apply i.succ).comp ht
    have hr : Continuous r := (continuous_apply (0 : Fin (n+1))).comp ht
    have eq (y : U) : (E (x y.val)).symm y.val.2 = (b y (v y),fun _ => r y) := by
      rw [LinearEquiv.symm_apply_eq,coord_formula M N he (a y) (ha y) (b y) (hb y)]
      change _ = a y ((cut n).symm (cut n (t y)))
      rw [LinearEquiv.symm_apply_apply]
      exact ((a y).apply_symm_apply _).symm
    apply (FiberBundle.Prod.isInducing_diag D.V.F D.V.E (L A).F (L A).E).continuous_iff.mpr
    apply Continuous.prodMk
    · apply (N.link.cont.comp (p.continuous.prodMk hv)).congr
      intro y
      change N.link.ev (p y) (v y) = ⟨x y.val,((E (x y.val)).symm y.val.2).1⟩
      rw [hb,eq]
    · apply (Bundle.Trivial.isInducing_toProd (Sph A) (Vec 1)).continuous_iff.mpr
      apply ((hx.comp continuous_subtype_val).prodMk
        (continuous_pi (fun _ : Fin 1 => hr))).congr
      intro y
      change (x y.val,fun _ : Fin 1 => r y) = (x y.val,((E (x y.val)).symm y.val.2).2)
      rw [eq]

lemma makeSplitting (h : Adjacent M N) :
    ∃ F : Splitting A D, Matches M N F.iso.equiv := by
  obtain ⟨E,he⟩ := matchingMaps M N h
  obtain ⟨f,hf⟩ := matchingIso M N h he
  have hr : (D.V.sum (L A)).rank = (A.V.pullback (j A)).rank := by
    change Module.finrank ℝ (D.V.F × Vec 1) = A.V.rank
    rw [Module.finrank_prod,show Module.finrank ℝ D.V.F = n from N.link.rank,M.link.rank]
    simp [Vec,Std]
  have ht : Matches M N f.equiv := by rw [funext hf]; exact he
  have first (z : Sph A) (u : Vec 1) : f.equiv z (0,u) = u 0 • z.val.val.2 := by
    obtain ⟨p,hp⟩ := FrameEquivalence.point N.B z
    obtain ⟨b,hb,_⟩ := N.link.linear z p hp
    have t := ht p (u 0) 0
    dsimp only at t
    rw [hb,map_zero,firstVector_eq,← h.1,hp] at t
    have eq : (fun _ : Fin 1 => u 0) = u := by funext i; rw [Subsingleton.elim i 0]
    rw [eq] at t
    have k := Bundle.TotalSpace.mk_inj.mp t
    exact k
  refine ⟨⟨hr,f,first,?_,?_⟩,ht⟩
  · intro z w
    obtain ⟨p,hp⟩ := FrameEquivalence.point N.B z
    obtain ⟨a,ha,ga⟩ := M.link.linear (j A z) p ((h.over p).symm.trans (congrArg (j A) hp))
    obtain ⟨b,hb,_⟩ := N.link.linear z p hp
    obtain ⟨v,rfl⟩ := b.surjective w
    have c := coord_formula M N ht a ha b hb
    have t := c 1 0
    erw [map_zero,first,one_smul] at t
    change A.g.inner (j A z) z.val.val.2 (f.equiv z (b v,fun _ => 0)) = _
    erw [t,c]
    refine (ga _ _).trans ?_
    change pairing (axis n) (Fin.cons 0 v) = 0
    rw [axis_pair]; rfl
  · intro z w u
    obtain ⟨p,hp⟩ := FrameEquivalence.point N.B z
    obtain ⟨a,ha,ga⟩ := M.link.linear (j A z) p ((h.over p).symm.trans (congrArg (j A) hp))
    obtain ⟨b,hb,gb⟩ := N.link.linear z p hp
    obtain ⟨v,rfl⟩ := b.surjective w
    obtain ⟨l,rfl⟩ := b.surjective u
    have c := coord_formula M N ht a ha b hb
    change A.g.inner (j A z) (f.equiv z (b v,fun _ => 0)) (f.equiv z (b l,fun _ => 0)) = _
    erw [c,c]
    refine (ga _ _).trans (Eq.trans ?_ (gb v l).symm)
    change pairing (Fin.cons 0 v) (Fin.cons 0 l) = pairing v l
    rw [pair_cons,zero_mul,zero_add]

/-- Simultaneously reverse the first axis and one axis of the complement. -/
lemma twoFlips (hn : 0 < n) :
    ∃ (g : SO (n+1)) (d : isometryGroup ℝ n), det d = -1 ∧
      ∀ (r : ℝ) (v : Vec n), g.val.val (Fin.cons r v) = Fin.cons (-r) (d.val v) := by
  obtain ⟨e,f,he,_,hf⟩ := determinantTheorem ℝ n ⟨0,hn⟩
  let z : UnitScalars ℝ := ⟨-1,by simp⟩
  let d := f z
  have hd : det d = -1 := by
    rw [← he,show d = f z from rfl,← hf,e.apply_symm_apply]
  let neg : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.neg ℝ
  have ho : blockLin neg d.val ∈ isometryGroup ℝ (n+1) := by
    intro x y
    induction x using cons_induction with
    | h r v =>
      induction y using cons_induction with
      | h s w =>
        rw [block_apply,block_apply,pair_cons,pair_cons,d.property]
        exact congrArg (· + pairing v w) (neg_mul_neg r s)
  have hs : (⟨blockLin neg d.val,ho⟩ : isometryGroup ℝ (n+1)) ∈ special ℝ (n+1) := by
    change LinearEquiv.det (blockLin neg d.val) = 1
    apply Units.ext
    have hm : neg.toLinearMap = (-1 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
      apply LinearMap.ext; intro v
      simp [neg]
    rw [block_det,← LinearEquiv.coe_det d.val,show (LinearEquiv.det d.val).val = -1 from hd,
      hm,LinearMap.det_smul,LinearMap.det_id,Module.finrank_self]
    norm_num
  exact ⟨⟨⟨_,ho⟩,hs⟩,d,hd,block_apply neg d.val⟩

lemma flipped_over (a : C(Sph A,Sph A)) (ha : Anti A a)
    (g : SO (n+1)) (d : isometryGroup ℝ n)
    (hg : ∀ r (v : Vec n), g.val.val (Fin.cons r v) = Fin.cons (-r) (d.val v))
    (p : P) : firstVector M (M.B.action.act p g) = a (firstVector M p) := by
  apply Subtype.ext
  apply Subtype.ext
  change M.link.ev (M.B.action.act p g) (axis n) = _
  rw [M.link.act,ha]
  change M.link.ev p (g.val.val (Fin.cons 1 (0 : Vec n))) = _
  rw [hg,map_zero,firstVector_eq,neg_one_smul]
  rfl

lemma fixedContinuous {a : C(Sph A,Sph A)} (F : Splitting A D)
    (b : ∀ z, D.V.E z ≃L[ℝ] D.V.E (a z))
    (hb : ∀ z w, (⟨j A (a z),F.iso.equiv (a z) (b z w,0)⟩ : A.V.Total) =
      ⟨j A z,F.iso.equiv z (w,0)⟩) :
    Continuous (fun p : D.V.Total => (⟨a p.1,b p.1 p.2⟩ : D.V.Total)) := by
  have hp : Continuous D.V.proj := FiberBundle.continuous_proj _ _
  let i := fun p : D.V.Total => (⟨p.1,p.2,0⟩ : (D.V.sum (L A)).Total)
  have hi : Continuous i := by
    apply (FiberBundle.Prod.isInducing_diag D.V.F D.V.E (L A).F (L A).E).continuous_iff.mpr
    exact continuous_id.prodMk ((Bundle.Trivial.homeomorphProd (Sph A) (Vec 1)).symm.continuous.comp
      (hp.prodMk continuous_const))
  let u := fun p : D.V.Total =>
    (⟨a p.1,F.iso.equiv (a p.1) (b p.1 p.2,0)⟩ : (A.V.pullback (j A)).Total)
  have hu : Continuous u := by
    apply Operations.into A.V (j A) (a.continuous.comp hp)
    exact ((Operations.lift_cont A.V (j A)).comp (F.iso.continuous.comp hi)).congr
      fun p => (hb p.1 p.2).symm
  have hc := (FiberBundle.Prod.isInducing_diag D.V.F D.V.E (L A).F (L A).E).continuous
  apply (hc.fst.comp (F.iso.continuous_inv.comp hu)).congr
  intro p
  exact congrArg (fun w : (D.V.sum (L A)).E (a p.1) => (⟨a p.1,w.1⟩ : D.V.Total))
    ((F.iso.equiv (a p.1)).symm_apply_apply (b p.1 p.2,0))

open BOrientationSpec LinearSignSpec

def coords {k l : ℕ} (e : k = l) : Vec l ≃L[ℝ] Eu k := by
  subst l
  exact eu ℝ k

lemma coords_apply {k l : ℕ} (e : k = l) (v : Vec l) :
    coords e v = WithLp.toLp 2 (fun i => v (Fin.cast e i)) := by
  subst l
  rfl

lemma posFrame {z : Sph A} {p : P} (hp : N.B.proj p = z) :
    ∃ b : BOrientationSpec.Frame D.V z, positive D z b ∧
      ∀ v, N.link.ev p v = ⟨z,b (coords N.link.rank v)⟩ := by
  subst z
  obtain ⟨b,hb,e⟩ := N.oriented p
  exact ⟨b,hb,fun v => by rw [coords_apply]; exact e v⟩

def reverseFiber {z y : Sph A} (u : Vec n ≃L[ℝ] Eu D.V.rank)
    (d : isometryGroup ℝ n) (b : BOrientationSpec.Frame D.V z)
    (c : BOrientationSpec.Frame D.V y) : D.V.E z ≃L[ℝ] D.V.E y :=
  ((u.trans b).symm.trans d.val.symm.toContinuousLinearEquiv).trans (u.trans c)

lemma reverseFiber_eval {z y : Sph A} (u : Vec n ≃L[ℝ] Eu D.V.rank)
    (d : isometryGroup ℝ n) (b : BOrientationSpec.Frame D.V z)
    (c : BOrientationSpec.Frame D.V y) (v : Vec n) :
    reverseFiber u d b c (b (u v)) = c (u (d.val.symm v)) := by
  change (u.trans c) (d.val.symm ((u.trans b).symm ((u.trans b) v))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma reverseFiber_sign {z y : Sph A} (u : Vec n ≃L[ℝ] Eu D.V.rank)
    (d : isometryGroup ℝ n) (hd : det d = -1)
    (b : BOrientationSpec.Frame D.V z) (c : BOrientationSpec.Frame D.V y) :
    sign ((b.trans (reverseFiber u d b c)).trans c.symm) = -1 := by
  have eq : ((b.trans (reverseFiber u d b c)).trans c.symm).toLinearEquiv =
      (u.toLinearEquiv.symm.trans d.val.symm).trans u.toLinearEquiv := by
    apply LinearEquiv.ext
    intro w
    obtain ⟨v,rfl⟩ := u.surjective w
    change c.symm (reverseFiber u d b c (b (u v))) = u (d.val.symm (u.symm (u v)))
    rw [reverseFiber_eval,ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [sign,eq,LinearEquiv.det_conj,LinearEquiv.det_symm,map_inv,Units.val_inv_eq_inv_val,
    show (LinearEquiv.det d.val).val = -1 from hd]
  norm_num

lemma reverseFiber_action {z y : Sph A} (u : Vec n ≃L[ℝ] Eu D.V.rank)
    (d : isometryGroup ℝ n) (hd : det d = -1)
    (b : BOrientationSpec.Frame D.V z) (c : BOrientationSpec.Frame D.V y)
    (hb : positive D z b) (hc : positive D y c) :
    (P202Specs.RelativeSingularChains.relativeHomologyFunctor ℤ ℤ (D.V.rank : ℤ)).map
      (induced (reverseFiber u d b c)) (generator D z) = -generator D y := by
  have e := DLinearSign.action ℤ _ _ _ b c (reverseFiber u d b c) 1 1
    (generator D z) (generator D y) hb hc
  rw [reverseFiber_sign u d hd,Units.val_one,one_mul,one_mul,neg_one_zsmul] at e
  exact e

/-- The complement vector stays fixed in the ambient bundle. In positive
frames at opposite points the same vector has coordinates related by a reflection. -/
lemma makeReflection (hn : 0 < n) (h : Adjacent M N) (F : Splitting A D)
    (he : Matches M N F.iso.equiv) (a : C(Sph A,Sph A)) (ha : Anti A a) :
    Nonempty (Reflection A D F a) := by
  obtain ⟨g,d,hd,hg⟩ := twoFlips hn
  choose p hp using FrameEquivalence.point N.B
  let q := fun z => M.B.action.act (p z) g
  have hq (z) : N.B.proj (q z) = a z := by
    rw [h.1,show q z = _ from rfl,flipped_over M a ha g d hg,← h.1,hp]
  choose b hb eb using fun z => posFrame N (hp z)
  choose c hc ec using fun z => posFrame N (hq z)
  let u := coords N.link.rank
  let t := fun z => reverseFiber u d (b z) (c z)
  have fixed (z : Sph A) (w : D.V.E z) :
      (⟨j A (a z),F.iso.equiv (a z) (t z w,0)⟩ : A.V.Total) =
        ⟨j A z,F.iso.equiv z (w,0)⟩ := by
    obtain ⟨w,rfl⟩ := (b z).surjective w
    obtain ⟨v,rfl⟩ := u.surjective w
    have t1 := he (p z) 0 v
    have t2 := he (q z) 0 (d.val.symm v)
    dsimp only at t1 t2
    rw [eb] at t1
    rw [ec] at t2
    unfold t
    rw [reverseFiber_eval]
    refine t2.trans (Eq.trans ?_ t1.symm)
    unfold q
    rw [M.link.act]
    apply congrArg (M.link.ev _)
    change g.val.val (Fin.cons 0 (d.val.symm v)) = _
    rw [hg,neg_zero,LinearEquiv.apply_symm_apply]
  exact ⟨ha,t,fixedContinuous F t fixed,fixed,
    fun z => reverseFiber_action u d hd (b z) (c z) (hb z) (hc z)⟩

lemma sphereHausdorff [T2Space X] (B : Plane X) : T2Space (Sph B) := by
  have : T2Space B.V.Total := by
    rw [t2Space_iff]
    intro x y h
    have hp := FiberBundle.continuous_proj B.V.F B.V.E
    by_cases e : x.1 = y.1
    · let i := trivializationAt B.V.F B.V.E x.1
      have hx : x ∈ i.source := i.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt _ _ _)
      have hy : y ∈ i.source := i.mem_source.mpr (e ▸
        (show x.1 ∈ i.baseSet from i.mem_source.mp hx))
      have ne : i x ≠ i y := fun k => h (i.injOn hx hy k)
      obtain ⟨u,v,ou,ov,xu,yv,dis⟩ := t2_separation ne
      exact ⟨i.source ∩ i ⁻¹' u,i.source ∩ i ⁻¹' v,
        i.continuousOn.isOpen_inter_preimage i.open_source ou,
        i.continuousOn.isOpen_inter_preimage i.open_source ov,
        ⟨hx,xu⟩,⟨hy,yv⟩,(dis.preimage i).mono Set.inter_subset_right Set.inter_subset_right⟩
    · obtain ⟨u,v,ou,ov,xu,yv,dis⟩ := t2_separation e
      exact ⟨_,_,ou.preimage hp,ov.preimage hp,xu,yv,dis.preimage _⟩
  exact inferInstanceAs (T2Space (↥{z : ↥(ThomSpec.disk B.V B.g) |
    B.g.inner z.val.1 z.val.2 z.val.2 = 1}))

/-- The same contractible space of positive frames serves both ranks.
Evaluating the first column changes the structure group to its stabilizer. -/
theorem step_conditional : stepType := by
  intro Y P _ _ _ _ n hn U M
  obtain ⟨B,hB,hp,ha⟩ := lowerPrincipal M hn
  obtain ⟨W,N,e⟩ := modelOfPrincipal B hB
  have h : Adjacent M N := by
    unfold Adjacent
    rw [e]
    exact ⟨hp,ha⟩
  obtain ⟨F,hF⟩ := makeSplitting M N h
  exact ⟨sphereHausdorff U,W,N,F,h.over,hF,makeReflection M N hn h F hF⟩

end JointTopology.SphereRank

theorem _root_.«JointTopology».«SphereRank».«antipodal» : _root_.«JointTopology».«SphereRank».«antipodalType» :=
  @_root_.«JointTopology».«SphereRank».«antipodal_conditional»
theorem _root_.«JointTopology».«SphereRank».«euler» : _root_.«JointTopology».«SphereRank».«eulerType» :=
  @_root_.«JointTopology».«SphereRank».«euler_conditional»
theorem _root_.«JointTopology».«SphereRank».«gysin» : _root_.«JointTopology».«SphereRank».«gysinType» :=
  @_root_.«JointTopology».«SphereRank».«gysin_conditional»
theorem _root_.«JointTopology».«SphereRank».«stable» : _root_.«JointTopology».«SphereRank».«stableType» :=
  @_root_.«JointTopology».«SphereRank».«stable_conditional» (@_root_.«JointTopology».«Characteristic».«complexificationExists».{0}) (@_root_.«JointTopology».«Characteristic».«pontryaginNatural».{0}) (@_root_.«JointTopology».«Characteristic».«pontryaginStable».{0})
theorem _root_.«JointTopology».«SphereRank».«step» : _root_.«JointTopology».«SphereRank».«stepType» :=
  @_root_.«JointTopology».«SphereRank».«step_conditional»
theorem _root_.«JointTopology».«SphereRank».«universal» : _root_.«JointTopology».«SphereRank».«universalType» :=
  @_root_.«JointTopology».«SphereRank».«universal_conditional»
