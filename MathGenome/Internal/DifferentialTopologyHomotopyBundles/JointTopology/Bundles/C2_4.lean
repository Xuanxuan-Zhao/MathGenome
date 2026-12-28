import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BThomClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CupCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalHomology

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BThomSum
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
open CategoryTheory
open Top03Specs.LocalSingular (vertex postcompose)
open scoped TensorProduct Simplicial
namespace JointTopology.EulerLaws
open BOrientationSpec BundleOrientationSpec ThomSpec ThomClassSpec LocalSystems
  EulerSpec ThomSumSpec CupCapSpec EulerLawsSpec
attribute [-instance] AddCommGroup.toIntModule
universe u w
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  {R : Type u} [CommRing R] {n : ℕ}

lemma reverseClass {L : System.{0,0,w} ℤ X} (t : constLine ℤ X ≅ L)
    {c : localH ℤ (base X) L n} {d e : ordinary R X n}
    (hd : represents R (K := constLine R X) (convert R t) c d)
    (he : represents R (K := constLine R X) (convert R (reverse t)) c e) : e = -d := by
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨b,rfl,hb⟩ := hd a ha
  obtain ⟨z,rfl,hz⟩ := he a ha
  have h : z = -b := by
    apply Subtype.ext
    apply Subtype.ext
    funext s
    change z.val.val s = -b.val.val s
    rw [hz,hb]
    change (Int.castRingHom R) (-(t.inv.app _ (a.val.val s) : ℤ)) = - (Int.castRingHom R) _
    rw [map_neg]; rfl
  rw [h]
  rfl

theorem reversal_conditional (images : imagesType.{u,w}) : reversalType.{u,w} := by
  intro X _ V O R _ h t
  exact reverseClass t ((images V O R h).2 t) ((images V O R h).2 _)

theorem zero_conditional (z : EulerSpec.zeroType.{u,w}) : EulerLawsSpec.zeroType.{u,w} := by
  intro X _ V h R _
  obtain ⟨hu,hz⟩ := z V h R
  obtain ⟨a,ha,he⟩ := (hz (Iso.refl _)).2
  refine ⟨hu,⟨a,ha,fun s => (he s).trans (map_one (Int.castRingHom R))⟩,fun t => ?_⟩
  exact reverseClass t (hz t).1 (hz _).1

theorem zeroPull_conditional (z : EulerSpec.zeroType.{u,w}) : zeroPullType.{u,w} := by
  intro X Y _ _ V W f h k R _
  obtain ⟨a,ha,he⟩ := (zero_conditional z V h R).2.1
  obtain ⟨b,hb,hf⟩ := (zero_conditional z W k R).2.1
  refine ⟨a,b,ha,hb,?_⟩
  rw [cast_eq]
  funext s
  exact (he s).trans (hf (postcompose (TopCat.ofHom f) s)).symm

lemma trivialFiber (V : VBundle ℝ X) (h : V.rank = 0) (x : X) : Subsingleton (V.E x) := by
  let := (Module.finrank_eq_zero_iff_of_free ℝ V.F).mp h
  exact (VectorBundle.continuousLinearEquivAt ℝ V.F V.E x).injective.subsingleton

open P202Specs.AlexanderWhitney (intervalInclusion)
lemma readFull {T : TopCat.{w}} {L : System.{u,u,w} R T} (a : Cochain L n)
    (s : P202Specs.SingularChains.Simplex T n) (h : 0+n ≤ n) :
    readFace a (intervalInclusion 0 n n h) s = a s := by
  have hi : intervalInclusion 0 n n h = 𝟙 _ := by
    ext j
    exact Nat.zero_add _
  rw [hi]
  apply (along L (𝟙 _) s).injective
  unfold readFace
  rw [LinearEquiv.apply_symm_apply]
  suffices ∀ (t : P202Specs.SingularChains.Simplex T n)
      (p : FundamentalGroupoid.mk (vertex s 0) ⟶ FundamentalGroupoid.mk (vertex t 0)),
      t = s → HEq p (𝟙 (FundamentalGroupoid.mk (vertex s 0))) → a t = L.map p (a s) by
    exact this _ (Top03Specs.LocalSingular.simplexArrow (𝟙 _) s)
      (congrArg (fun f : (TopCat.toSSet.obj T).obj (Opposite.op ⦋n⦌) ⟶ _ => f s)
        ((TopCat.toSSet.obj T).map_id _)) (Top03Specs.LocalSingular.simplexArrow_id s)
  intro t p ht hp
  subst t
  rw [eq_of_heq hp,L.map_id]
  rfl

theorem unit_conditional : unitType.{u,w} := by
  intro X _ V W h
  let := trivialFiber V h
  refine ⟨?_,?_,?_⟩
  · exact ⟨fun x => { toFun := fun z => z.2
                      invFun := fun z => (0,z)
                      left_inv := fun z => Prod.ext (Subsingleton.elim _ _) rfl
                      right_inv := fun _ => rfl
                      map_add' := fun _ _ => rfl
                      map_smul' := fun _ _ => rfl
                      continuous_toFun := continuous_snd
                      continuous_invFun := continuous_const.prodMk continuous_id },
      fun _ _ => rfl, (right V W).hom.continuous⟩
  · exact ⟨fun x => { toFun := fun z => z.1
                      invFun := fun z => (z,0)
                      left_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
                      right_inv := fun _ => rfl
                      map_add' := fun _ _ => rfl
                      map_smul' := fun _ _ => rfl
                      continuous_toFun := continuous_fst
                      continuous_invFun := continuous_id.prodMk continuous_const },
      fun _ _ => rfl, (left W V).hom.continuous⟩
  · intro R _ L n b s
    unfold cup
    rw [readFull]
    exact ⟨rfl,rfl⟩

lemma thomRep (V : VBundle ℝ X) (O : Orientation V) (h : 0 < V.rank) :
    ∃ a : Z V O, Thom V O a := by
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (ThomClass.thomClass V O h)
  refine ⟨a,fun e he => ?_⟩
  rw [ha]
  exact ThomClass.normalized_thomClass V O h e he

lemma restrictRep (res : restrictionType.{w}) (V : VBundle ℝ X) (O : Orientation V)
    (h : 0 < V.rank) (a : Z V O)
    (ha : normalized V O (ThomClass.canonicalLift V) (Submodule.Quotient.mk a)) :
    ∃ b : cycles ℤ (base X) O.system V.rank,
      Submodule.Quotient.mk b = integralEuler V O h ∧
      ∀ s, b.val.val s = collapse.hom.app (O.system.obj ⟨vertex s 0⟩)
        (a.val.val (postcompose (sectionMap V).map s)) :=
  (res V O h).1 _ (fun x => (BundleOrientation.bridge V x).1.choose_spec) _ ha
    (dropCycles ℤ _ _ _ a) rfl

lemma canon (V : VBundle ℝ X) (O : Orientation V) {a : Z V O} (ha : Thom V O a) :
    normalized V O (ThomClass.canonicalLift V) (Submodule.Quotient.mk a) :=
  ha _ (fun x => (BundleOrientation.bridge V x).1.choose_spec)

lemma scalarInv (M : ModuleCat.{0} ℤ) (z : M) :
    scalarMap ℤ M z = collapse.inv.app M z := by
  suffices ∀ (f : ℤ →+* ℤ) (h : f = RingHom.id ℤ),
    (TensorProduct.mk ℤ ((ModuleCat.restrictScalars f).obj (ModuleCat.of ℤ ℤ)) M (1 : ℤ) z :
      (ModuleCat.extendScalars f).obj M) =
    (eqToIso (congrArg (fun g : ℤ →+* ℤ => ModuleCat.extendScalars.{0} g) h) ≪≫
      ModuleCat.extendScalarsId ℤ).inv.app M z from this _ (Subsingleton.elim _ _)
  intro f h
  subst f
  rfl

lemma scalarCollapse (M : ModuleCat.{0} ℤ) (z : (ModuleCat.extendScalars (Int.castRingHom ℤ)).obj M) :
    scalarMap ℤ M (collapse.hom.app M z) = z := by
  rw [scalarInv]
  exact Iso.hom_inv_id_apply (collapse.app M) z

lemma continuousScale (V : VBundle ℝ X) {T : Type w} [TopologicalSpace T]
    (f : T → V.Total) (hf : Continuous f) (r : T → ℝ) (hr : Continuous r) :
    Continuous (fun t => (⟨(f t).1,r t • (f t).2⟩ : V.Total)) := by
  rw [continuous_iff_continuousAt]
  intro t
  let i := BOrientation.center V (f t).1
  let := i.property
  have hp := (FiberBundle.continuous_proj V.F V.E).comp hf
  have hi : (f t).1 ∈ i.val.baseSet := BOrientation.mem V _
  apply i.val.continuousAt_of_comp_left (f := fun y => (⟨(f y).1,r y • (f y).2⟩ : V.Total)) hp.continuousAt hi
  have hc := (i.val.continuousAt (i.val.mem_source.mpr hi)).comp hf.continuousAt
  apply (hp.continuousAt.prodMk (hr.continuousAt.smul hc.snd)).congr
  filter_upwards [hp.continuousAt.preimage_mem_nhds (i.val.open_baseSet.mem_nhds hi)] with y hy
  exact Prod.ext (i.val.coe_fst' (x := (⟨(f y).1,r y • (f y).2⟩ : V.Total)) hy).symm ((i.val.linear ℝ hy).map_smul (r y) (f y).2).symm

open LocalHomology.Prism in
lemma prismExact {A B : TopCat.{w}} (G : C(unitInterval × A,B))
    (K : System.{0,0,w} ℤ B) (L : System.{0,0,w} ℤ A)
    (b : pullback (endpoint G 1) K ⟶ L)
    (a : Cochain K n) (ha : coboundary K n a = 0)
    (hz : ∀ s, a (postcompose (endpoint G 0) s) = 0) :
    exactIn L ∅ ∅ n (pull (endpoint G 1) (K := K) b n a) := by
  have h0 : pull (endpoint G 0) (K := K) (η G K ≫ b) n a = 0 := by
    funext s
    rw [Compare.pull_eval,hz,map_zero]
    rfl
  cases n with
  | zero =>
    change _ = (0 : Cochain L 0)
    rw [backward_zero G b,ha,map_zero,h0,add_zero]
  | succ n =>
    refine ⟨backward G b n a,⟨fun s hs => (hs (Top03Specs.LocalSingular.initial _)).elim,
      fun s hs => (hs (Top03Specs.LocalSingular.initial _)).elim⟩,?_⟩
    rw [backward_succ G b,ha,map_zero,h0,zero_add,add_zero]

lemma exactZero {A : TopCat.{w}} (L : System.{0,0,w} ℤ A) (a : cycles ℤ ⟨A,∅⟩ L n)
    (h : exactIn L ∅ ∅ n a.val.val) :
    (Submodule.Quotient.mk a : localH ℤ ⟨A,∅⟩ L n) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change a.val ∈ boundaries ℤ _ _ _
  cases n with
  | zero => exact show a.val = 0 from Subtype.ext h
  | succ n =>
    obtain ⟨b,hb,he⟩ := h
    exact ⟨⟨b,hb.1⟩,Subtype.ext he⟩

open LocalHomology.Prism in
lemma prismAt {A B : TopCat.{w}} (G : C(unitInterval × A,B))
    (K : System.{0,0,w} ℤ B) (L : System.{0,0,w} ℤ A)
    (g : A ⟶ B) (he : endpoint G 1 = g)
    (b : pullback g K ⟶ L)
    (a : Cochain K n) (ha : coboundary K n a = 0)
    (hz : ∀ s, a (postcompose (endpoint G 0) s) = 0) :
    exactIn L ∅ ∅ n (pull g (K := K) b n a) := by
  subst g
  exact prismExact G K L b a ha hz

lemma vanishesAlong {A : TopCat.{w}} {P : P202Specs.RelativeSingularChains.Pair.{w}}
    {L : System.{0,0,w} ℤ P.space} (a : RelativeCochain P L n) (f : A ⟶ P.space)
    (h : ∀ x, f x ∈ P.subspace) :
    ∀ t, a.val (postcompose f t) = 0 :=
  fun t => a.property _ (fun y => h (Top03Specs.LocalSingular.realize t y))

open LocalHomology.Prism in
lemma sectionExact (V : VBundle ℝ X) (O : Orientation V) (s : ∀ x, V.E x)
    (hs : Continuous (fun x => (⟨x,s x⟩ : V.Total))) (hn : ∀ x, s x ≠ 0)
    (a : Z V O) :
    exactIn (X := TopCat.of X) O.system ∅ ∅ V.rank
      (pull (sectionMap V).map (K := coeff V O) (sectionCoeff V O) _ a.val.val) := by
  let G : C(unitInterval × X,V.Total) :=
    ⟨fun p => ⟨p.2,(1-p.1.val) • s p.2⟩,
      continuousScale V _ (hs.comp continuous_snd) _ (by fun_prop)⟩
  have e : endpoint (X := TopCat.of X) (Y := TopCat.of V.Total) G 1 = (sectionMap V).map := by
    ext x : 1
    change (⟨x,(1-(1:ℝ)) • s x⟩ : V.Total) = ⟨x,0⟩
    rw [sub_self,zero_smul]
  refine prismAt (A := TopCat.of X) (B := TopCat.of V.Total) G (coeff V O) O.system
    (sectionMap V).map e (sectionCoeff V O) a.val.val ?_ ?_
  · exact congrArg Subtype.val (LinearMap.mem_ker.mp a.property)
  · refine vanishesAlong (A := TopCat.of X) (P := punctured V) (L := coeff V O)
      a.val (endpoint (X := TopCat.of X) (Y := TopCat.of V.Total) G 0) ?_
    intro x
    change (1-(0:ℝ)) • s x ≠ 0
    rw [sub_zero,one_smul]
    exact hn x

lemma imageZero {L : System.{0,0,w} ℤ X} {K : System.{u,u,w} R X}
    (f : ∀ x, L.obj x →+ K.obj x) {c : localH ℤ (base X) L n} {d : localH R (base X) K n}
    (h : represents R (K := K) f c d) (hc : c = 0) : d = 0 := by
  obtain ⟨b,hb,he⟩ := h 0 hc.symm
  have e : b = 0 := Subtype.ext (Subtype.ext (funext fun t => (he t).trans (map_zero _)))
  rw [← hb,e]
  rfl

theorem nonzero_conditional (res : restrictionType.{w}) (images : imagesType.{u,w})
    (z : EulerSpec.zeroType.{u,w}) : nonzeroType.{u,w} := by
  intro X _ V s hs hn R _
  constructor
  · intro O h
    obtain ⟨a,ha⟩ := thomRep V O h
    obtain ⟨b,hb,he⟩ := restrictRep res V O h a (canon V O ha)
    have e : integralEuler V O h = 0 := by
      rw [← hb]
      apply exactZero
      rw [funext he]
      exact sectionExact V O s hs hn a
    exact ⟨e,imageZero _ (images V O R h).1 e⟩
  · intro h
    obtain ⟨a,ha,_⟩ := (z V h R).1
    have e : a = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      funext t
      let x := vertex t 0
      let := trivialFiber V h x
      exact (hn x (Subsingleton.elim _ _)).elim
    have hc : zeroEuler V h = 0 := by rw [← ha,e]; rfl
    exact ⟨hc,imageZero _ ((z V h R).2 _).1 hc⟩

section Natural
variable (V : VBundle ℝ X) (O : Orientation V) (W : VBundle ℝ Y) (D : Orientation W)
  (f : C(X,Y)) (a : ∀ x, V.E x ≃L[ℝ] W.E (f x))
  (hc : Continuous (fun p : V.Total => (⟨f p.1, a p.1 p.2⟩ : W.Total)))
  (η : O.system ≅ pullback (TopCat.ofHom f) D.system)
  (θ : coeff V O ≅ pullback (totalMap V W f a hc).map (coeff W D))

def onZero (m : ℕ) (b : RelativeCochain (punctured V) (coeff V O) m) :
    Cochain (X := TopCat.of X) O.system m := fun t =>
  collapse.hom.app (O.system.obj ⟨vertex t 0⟩) (b.val (postcompose (sectionMap V).map t))

lemma collapseMap (M N : ModuleCat.{0} ℤ) (g : M ≅ N)
    (k : (ModuleCat.extendScalars (Int.castRingHom ℤ)).obj M ≅
      (ModuleCat.extendScalars (Int.castRingHom ℤ)).obj N)
    (hk : ∀ z, k.hom (scalarMap ℤ M z) = scalarMap ℤ N (g.hom z))
    (z : (ModuleCat.extendScalars (Int.castRingHom ℤ)).obj N) :
    collapse.hom.app M (k.inv z) = g.inv (collapse.hom.app N z) := by
  apply (collapse.app M).symm.toLinearEquiv.injective
  change collapse.inv.app M (collapse.hom.app M _) = collapse.inv.app M _
  rw [← scalarInv,← scalarInv,scalarCollapse]
  apply k.toLinearEquiv.injective
  rw [Iso.toLinearEquiv_apply,Iso.inv_hom_id_apply,Iso.toLinearEquiv_apply,hk,
    Iso.inv_hom_id_apply,scalarCollapse]

lemma pullZero (hr : V.rank = W.rank)
    (hη : ∀ x z, η.hom.app ⟨x⟩ (O.fiber x z) = D.fiber (f x) (homologyMap V W f a hr x z))
    (hθ : ∀ (p : V.Total) z, θ.hom.app ⟨p⟩ (image V O ℤ p.1 z) =
          image W D ℤ (f p.1) (homologyMap V W f a hr p.1 z))
    {m k : ℕ} (e : m = k) (b : RelativeCochain (punctured W) (coeff W D) k) :
    onZero V O m (cast (congrArg (fun n => RelativeCochain (punctured V) (coeff V O) n) e.symm)
      (relativePull (totalMap V W f a hc) (L := coeff V O) (K := coeff W D) θ.inv k b)) =
    cast (congrArg (Cochain (X := TopCat.of X) O.system) e.symm)
      (pull (TopCat.ofHom f) (K := D.system) η.inv k (onZero W D k b)) := by
  subst k
  rw [cast_eq,cast_eq]
  let B : Cochain (X := TopCat.of X) (pullback (TopCat.ofHom f) (line W D ℤ)) m :=
    fun t => b.val (postcompose (TopCat.ofHom f ≫ (sectionMap W).map) t)
  have be : (fun t => b.val (postcompose ((sectionMap V).map ≫ (totalMap V W f a hc).map) t)) = B := by
    -- The coefficient depends only on the base projection.
    have aux : ∀ (g : ∀ x, W.E (f x))
        (hg : Continuous (fun x => (⟨f x,g x⟩ : W.Total))), g = (fun _ => 0) →
        (fun t => b.val (postcompose (TopCat.ofHom (X := TopCat.of X) (Y := TopCat.of W.Total)
          ⟨fun x => (⟨f x,g x⟩ : W.Total),hg⟩) t)) = B := by
      rintro _ _ rfl
      rfl
    exact aux (fun x => a x 0) ((totalMap V W f a hc).map.hom.continuous.comp
      (sectionMap V).map.hom.continuous) (funext fun x => map_zero _)
  funext t
  let x := vertex t 0
  have hk : ∀ z, (θ.app ⟨⟨x,0⟩⟩).hom (scalarMap ℤ (O.system.obj ⟨x⟩) z) =
      scalarMap ℤ (D.system.obj ⟨f x⟩) ((η.app ⟨x⟩).hom z) := by
    intro z
    obtain ⟨v,rfl⟩ := (O.fiber x).surjective z
    change θ.hom.app ⟨⟨x,0⟩⟩ (image V O ℤ x v) = scalarMap ℤ (D.system.obj ⟨f x⟩) (η.hom.app ⟨x⟩ (O.fiber x v))
    rw [hη]
    exact hθ ⟨x,0⟩ v
  exact (congrArg (fun z => collapse.hom.app (O.system.obj ⟨x⟩)
    ((θ.app ⟨⟨x,0⟩⟩).inv z)) (congrFun be t)).trans
      (collapseMap _ _ (η.app ⟨x⟩) (θ.app ⟨⟨x,0⟩⟩) hk (B t))

def extendC (R : Type u) [CommRing R] (n : ℕ) (b : Cochain (X := TopCat.of X) O.system n) :
    Cochain (X := TopCat.of X) (line V O R) n :=
  fun t => scalarMap R _ (b t)

lemma extendPull (R : Type u) [CommRing R] {m k : ℕ} (e : m = k)
    (b : Cochain (X := TopCat.of Y) D.system k) :
    extendC V O R m (cast (congrArg (Cochain (X := TopCat.of X) O.system) e.symm)
      (pull (TopCat.ofHom f) (K := D.system) η.inv k b)) =
    cast (congrArg (Cochain (X := TopCat.of X) (line V O R)) e.symm)
      (pull (TopCat.ofHom f) (K := line W D R)
        (Functor.isoWhiskerRight η (ModuleCat.extendScalars (Int.castRingHom R))).inv k
        (extendC W D R k b)) := by
  subst k
  rfl

theorem natural_conditional (res : restrictionType.{w}) (images : imagesType.{u,w}) :
    EulerLawsSpec.naturalType.{u,w} := by
  intro X Y _ _ V O W D f a hc hr h R _
  obtain ⟨η,hη,θ,hθ,H⟩ := ThomClass.natural V O W D f a hc hr h
  obtain ⟨b,hb⟩ := thomRep W D (hr ▸ h)
  obtain ⟨c,hc',hn⟩ := H (ThomClass.canonicalLift V) (ThomClass.canonicalLift W)
    (fun x => (BundleOrientation.bridge V x).1.choose_spec)
    (fun x => (BundleOrientation.bridge W x).1.choose_spec) b (canon W D hb)
  obtain ⟨v,hv,ev⟩ := restrictRep res V O h c hn
  obtain ⟨w,hw,ew⟩ := restrictRep res W D (hr ▸ h) b (canon W D hb)
  have E : v.val.val = cast (congrArg (Cochain (X := TopCat.of X) O.system) hr.symm)
      (pull (TopCat.ofHom f) (K := D.system) η.inv W.rank w.val.val) := by
    rw [funext ev,funext ew]
    exact (congrArg (onZero V O _) hc').trans (pullZero V O W D f a hc η θ hr hη hθ hr b.val)
  refine ⟨η,hη,⟨v,w,hv,hw,E⟩,?_⟩
  obtain ⟨v',hv',ev'⟩ := (images V O R h).1 v hv
  obtain ⟨w',hw',ew'⟩ := (images W D R (hr ▸ h)).1 w hw
  refine ⟨v',w',hv',hw',?_⟩
  rw [funext ev',funext ew']
  exact (congrArg (extendC V O R _) E).trans (extendPull V O W D f η R hr w.val.val)
end Natural

open DiskSpec LinearSignSpec in
lemma negSign {m : ℕ} (h : Odd m) :
    sign (ContinuousLinearEquiv.neg ℝ : E m ≃L[ℝ] E m) = -1 := by
  unfold sign
  rw [LinearEquiv.coe_det]
  have e : (ContinuousLinearEquiv.neg ℝ : E m ≃L[ℝ] E m).toLinearEquiv.toLinearMap =
      (-1:ℝ) • (LinearMap.id : E m →ₗ[ℝ] E m) := by
    ext v
    simp
  rw [e,LinearMap.det_smul,LinearMap.det_id,mul_one,finrank_euclideanSpace_fin,h.neg_one_pow]
  norm_num

def minus (V : VBundle ℝ X) (x : X) : V.E x ≃L[ℝ] V.E x :=
  ContinuousLinearEquiv.neg ℝ

lemma minusAction (V : VBundle ℝ X) (ho : Odd V.rank) (x : X) (z : H V x) :
    homologyMap V V (ContinuousMap.id X) (minus V) rfl x z = -z := by
  let b := frame V (BOrientation.center V x) x (BOrientation.mem V x)
  have hb := BOrientation.oriented V b
  have E := DLinearSign.action ℤ _ _ _ b b (minus V x) 1 1 _ _ hb hb
  have e : (b.trans (minus V x)).trans b.symm = ContinuousLinearEquiv.neg ℝ := by
    ext v
    simp [minus]
  rw [e,negSign ho,Units.val_one,one_mul,one_mul,neg_one_zsmul] at E
  let g : H V x →ₗ[ℤ] H V x :=
    ((P202Specs.RelativeSingularChains.relativeHomologyFunctor ℤ ℤ (V.rank : ℤ)).map
      (LinearSignSpec.induced (minus V x))).hom
  have eg : g = -LinearMap.id :=
    BundleOrientation.ext_gen (BundleOrientation.chosen_gen V x) E
  exact DFunLike.congr_fun eg z

lemma twice {M : Type*} [AddCommGroup M] (x : M) (h : x = -x) : (2:ℤ) • x = 0 := by
  rw [two_zsmul]
  exact neg_eq_iff_add_eq_zero.mp h.symm

theorem odd_conditional (res : restrictionType.{w}) (images : imagesType.{u,w}) :
    oddType.{u,w} := by
  intro X _ V O R _ h ho
  have hc : Continuous (fun p : V.Total => (⟨p.1,minus V p.1 p.2⟩ : V.Total)) := by
    simpa [minus] using continuousScale V id continuous_id (fun _ => -1) continuous_const
  obtain ⟨η,hη,⟨a,b,ha,hb,e⟩,_⟩ :=
    natural_conditional res images V O V O (ContinuousMap.id X) (minus V) hc rfl h R
  have hinv (x : X) (z : O.system.obj ⟨x⟩) : η.inv.app ⟨x⟩ z = -z := by
    obtain ⟨v,rfl⟩ := (O.fiber x).surjective z
    apply (η.app ⟨x⟩).toLinearEquiv.injective
    change (η.app ⟨x⟩).hom ((η.app ⟨x⟩).inv _) = η.hom.app ⟨x⟩ _
    rw [Iso.inv_hom_id_apply,map_neg,hη,minusAction V ho,map_neg,neg_neg]
    rfl
  have hab : a = -b := by
    apply Subtype.ext
    apply Subtype.ext
    exact e.trans (funext fun t => hinv (vertex t 0) (b.val.val t))
  obtain ⟨c,hc',ec⟩ := (images V O R h).1 a ha
  obtain ⟨d,hd,ed⟩ := (images V O R h).1 b hb
  have hcd : c = -d := by
    apply Subtype.ext
    apply Subtype.ext
    funext t
    change c.val.val t = -d.val.val t
    rw [ec,ed,hab]
    exact map_neg _ _
  constructor
  · apply twice
    exact ha.symm.trans ((congrArg Submodule.Quotient.mk hab).trans (congrArg Neg.neg hb))
  · apply twice
    exact hc'.symm.trans ((congrArg Submodule.Quotient.mk hcd).trans (congrArg Neg.neg hd))

section Product
variable {T U' : TopCat.{w}} {A B : System.{0,0,w} ℤ T}
  {P Q : System.{u,u,w} R T}

def pairMap (f : Change A P) (g : Change B Q) (x : FundamentalGroupoid T) :
    A.obj x →+ B.obj x →+ (tensor P Q).obj x where
  toFun a := ((TensorProduct.mk R _ _ (f.app x a)).toAddMonoidHom.comp (g.app x))
  map_zero' := by ext b; change f.app x 0 ⊗ₜ[R] g.app x b = 0; rw [map_zero,TensorProduct.zero_tmul]
  map_add' a b := by
    ext z
    change f.app x (a+b) ⊗ₜ[R] g.app x z =
      f.app x a ⊗ₜ[R] g.app x z + f.app x b ⊗ₜ[R] g.app x z
    rw [map_add,TensorProduct.add_tmul]

lemma balanced {M N H : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup H]
    [m : Module ℤ M] [n : Module ℤ N] (b : M →+ N →+ H) (r : ℤ) (x : M) (y : N) :
    b (m.smul r x) y = b x (n.smul r y) := by
  rw [int_smul_eq_zsmul m,int_smul_eq_zsmul n,map_zsmul,map_zsmul]
  rfl

def pairChange (f : Change A P) (g : Change B Q) : Change (tensor A B) (tensor P Q) where
  app x := TensorProduct.liftAddHom (pairMap f g x) (balanced _)
  comm := by
    intro x y p z
    induction z using TensorProduct.inductionOn with
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
    | tmul a b =>
      change (TensorProduct.liftAddHom (pairMap f g y) (balanced _))
        (A.map p a ⊗ₜ[ℤ] B.map p b) =
        P.map p (f.app x a) ⊗ₜ[R] Q.map p (g.app x b)
      rw [← f.comm,← g.comm]
      rfl

lemma restrictExact {K : System.{0,0,w} ℤ U'} (f : T ⟶ U') (d : Change (pullback f K) P)
    (S D : Set U') (m : ℕ) (a : Cochain K m) (ha : exactIn K S D m a) :
    exactIn P ∅ ∅ m (coMap d (restrictAlong f a)) := by
  cases m with
  | zero =>
    change a = 0 at ha
    change _ = (0 : Cochain P 0)
    subst a
    funext s
    exact map_zero _
  | succ m =>
    obtain ⟨b,_,rfl⟩ := ha
    refine ⟨coMap d (restrictAlong f b),⟨fun s hs => (hs (Top03Specs.LocalSingular.initial _)).elim,
      fun s hs => (hs (Top03Specs.LocalSingular.initial _)).elim⟩,?_⟩
    funext s
    rw [Compare.coboundary_eval]
    change _ = d.app ⟨vertex s 0⟩ (coboundary K m b (postcompose f s))
    rw [Compare.coboundary_eval,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    congr 1
    exact (CupCap.read_map d (SimplexCategory.δ i) s (restrictAlong f b)).symm

lemma mapCup (f : Change A P) (g : Change B Q) {p q m : ℕ} (h : p+q=m)
    (a : Cochain A p) (b : Cochain B q) :
    coMap (pairChange f g) (cup h a b) = cup h (coMap f a) (coMap g b) := by
  funext s
  unfold cup
  rw [← CupCap.read_map,← CupCap.read_map]
  rfl

variable (V W : VBundle ℝ X) (O : Orientation V) (D : Orientation W)
  (S : Orientation (V.sum W))

def readSection (a : Z V O) : Cochain (X := TopCat.of X) (line V O ℤ) V.rank :=
  fun t => a.val.val (postcompose (sectionMap V).map t)

lemma sectionImage (res : restrictionType.{w}) (images : imagesType.{u,w})
    (R : Type u) [CommRing R] (h : 0 < V.rank) (a : Z V O) (ha : Thom V O a) :
    ∃ b : cycles R (base X) (line V O R) V.rank,
      Submodule.Quotient.mk b = euler V O R h ∧
      b.val.val = coMap (reduceLine V O R) (readSection V O a) := by
  obtain ⟨b,hb,eb⟩ := restrictRep res V O h a (canon V O ha)
  obtain ⟨c,hc,ec⟩ := (images V O R h).1 b hb
  refine ⟨c,hc,?_⟩
  funext t
  rw [ec,eb]
  rfl

lemma sumExact (R : Type u) [CommRing R] (j : line (V.sum W) S ℤ ≅ Lines V W O D)
    (a : Z V O) (b : Z W D) (c : Z (V.sum W) S)
    (h : exactIn (L V W O D) (U V W) (ThomSumSpec.B V W) (V.sum W).rank
      (product V W O D a b - convertSum V W O D S j c)) :
    exactIn (X := TopCat.of X) (tensor (X := TopCat.of X) (line V O R) (line W D R))
      ∅ ∅ (V.sum W).rank
      (cup (rankEq V W) (coMap (reduceLine V O R) (readSection V O a))
        (coMap (reduceLine W D R) (readSection W D b)) -
        coMap (pairChange (reduceLine V O R) (reduceLine W D R))
          (fun s => j.hom.app ⟨vertex s 0⟩ (readSection _ S c s))) := by
  rw [← mapCup]
  let d := pairChange (reduceLine V O R) (reduceLine W D R)
  let d' : Change (pullback (sectionMap (V.sum W)).map (L V W O D))
      (tensor (X := TopCat.of X) (line V O R) (line W D R)) :=
    ⟨d.app,by rintro x y ⟨p⟩ z; exact d.comm (FundamentalGroupoid.fromPath (.mk p)) z⟩
  have H := restrictExact (K := L V W O D) (sectionMap (V.sum W)).map d' _ _ _ _ h
  refine Eq.mp (congrArg (exactIn (X := TopCat.of X)
    (tensor (X := TopCat.of X) (line V O R) (line W D R)) ∅ ∅ (V.sum W).rank) ?_) H
  funext t
  exact map_sub (d.app ⟨vertex t 0⟩) _ _

theorem sum_conditional (res : restrictionType.{w}) (images : imagesType.{u,w})
    (ints : imagesType.{0,w}) (sum : ThomSumSpec.sumType.{w}) : EulerLawsSpec.sumType.{u,w} := by
  intro X _ V W O D S h k l R _
  obtain ⟨i,j,ord,H⟩ := sum V W O D S
  obtain ⟨a,ha⟩ := thomRep V O h
  obtain ⟨b,hb⟩ := thomRep W D k
  obtain ⟨c,hc,hp⟩ := H a b ha hb
  obtain ⟨a',ha',ea⟩ := sectionImage V O res images R h a ha
  obtain ⟨b',hb',eb⟩ := sectionImage W D res images R k b hb
  obtain ⟨c',hc',ec⟩ := sectionImage _ S res ints ℤ l c hc
  obtain ⟨e,he,ee⟩ := sectionImage _ S res images R l c hc
  have E : c'.val.val = readSection _ S c := by
    rw [ec]
    funext t
    exact scalarCollapse _ _
  refine ⟨i,j,pairChange (reduceLine V O R) (reduceLine W D R),ord,fun _ _ _ => rfl,
    a',b',c',e,ha',hb',hc',he,by rw [E,ee],?_⟩
  rw [ea,eb,E]
  exact sumExact V W O D S R j a b c hp
end Product
end JointTopology.EulerLaws

universe v8_closure_db2a064f69e854bc_u0 v8_closure_db2a064f69e854bc_u1
theorem _root_.«JointTopology».«EulerLaws».«natural» : _root_.«JointTopology».«EulerLawsSpec».«naturalType».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} :=
  @_root_.«JointTopology».«EulerLaws».«natural_conditional».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} (@_root_.«JointTopology».«Euler».«restriction».{v8_closure_db2a064f69e854bc_u1}) (@_root_.«JointTopology».«Euler».«images».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1})
theorem _root_.«JointTopology».«EulerLaws».«nonzero» : _root_.«JointTopology».«EulerLawsSpec».«nonzeroType».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} :=
  @_root_.«JointTopology».«EulerLaws».«nonzero_conditional».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} (@_root_.«JointTopology».«Euler».«restriction».{v8_closure_db2a064f69e854bc_u1}) (@_root_.«JointTopology».«Euler».«images».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1}) (@_root_.«JointTopology».«Euler».«zero».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1})
theorem _root_.«JointTopology».«EulerLaws».«odd» : _root_.«JointTopology».«EulerLawsSpec».«oddType».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} :=
  @_root_.«JointTopology».«EulerLaws».«odd_conditional».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} (@_root_.«JointTopology».«Euler».«restriction».{v8_closure_db2a064f69e854bc_u1}) (@_root_.«JointTopology».«Euler».«images».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1})
theorem _root_.«JointTopology».«EulerLaws».«reversal» : _root_.«JointTopology».«EulerLawsSpec».«reversalType».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} :=
  @_root_.«JointTopology».«EulerLaws».«reversal_conditional».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} (@_root_.«JointTopology».«Euler».«images».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1})
theorem _root_.«JointTopology».«EulerLaws».«sum» : _root_.«JointTopology».«EulerLawsSpec».«sumType».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} :=
  @_root_.«JointTopology».«EulerLaws».«sum_conditional».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} (@_root_.«JointTopology».«Euler».«restriction».{v8_closure_db2a064f69e854bc_u1}) (@_root_.«JointTopology».«Euler».«images».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1}) (@_root_.«JointTopology».«Euler».«images».{0, v8_closure_db2a064f69e854bc_u1}) (@_root_.«JointTopology».«ThomSum».«sum».{v8_closure_db2a064f69e854bc_u1})
theorem _root_.«JointTopology».«EulerLaws».«unit» : _root_.«JointTopology».«EulerLawsSpec».«unitType».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} :=
  @_root_.«JointTopology».«EulerLaws».«unit_conditional».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1}
theorem _root_.«JointTopology».«EulerLaws».«zero» : _root_.«JointTopology».«EulerLawsSpec».«zeroType».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} :=
  @_root_.«JointTopology».«EulerLaws».«zero_conditional».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} (@_root_.«JointTopology».«Euler».«zero».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1})
theorem _root_.«JointTopology».«EulerLaws».«zeroPull» : _root_.«JointTopology».«EulerLawsSpec».«zeroPullType».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} :=
  @_root_.«JointTopology».«EulerLaws».«zeroPull_conditional».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1} (@_root_.«JointTopology».«Euler».«zero».{v8_closure_db2a064f69e854bc_u0, v8_closure_db2a064f69e854bc_u1})
