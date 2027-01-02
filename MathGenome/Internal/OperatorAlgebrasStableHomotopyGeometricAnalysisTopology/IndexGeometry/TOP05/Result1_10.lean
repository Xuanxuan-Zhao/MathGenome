import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_10
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BrownSpaces
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_StableSuspension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_OmegaAdjoints

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.StableModels
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointTopology.Homotopy Function
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.Brown
open BrownSpec Cohomology IndexGeometry.TOP05.Sequential ExactSpec TriangleSpec CofiberSpec
set_option maxHeartbeats 1000000
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private weakHausdorff_kification compactlyGenerated_interval_prod compactlyGenerated_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private forgetKification forgetKification_weakEquivalence kified from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_OmegaAdjoints
open private forward_free target_eq iterate_structure level_zero_transport comp_suspMap_heq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_StableSuspension

open P202Specs.Topology
lemma forgetBij (X : CW.{u}) (Y : BasedSpace.{u}) :
    Bijective (ConnectedLiftSpec.post (forgetKification Y) X.val) := by
  let : UCompactlyGeneratedSpace.{u} X.val := X.property.1.1
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b fun f g h => ?_
    obtain ⟨H⟩ := Cofiber.hom (a := (forgetKification Y).comp f)
      (b := (forgetKification Y).comp g) h
    let : UCompactlyGeneratedSpace.{u} (I × X.val) := compactlyGenerated_interval_prod
    have hK := intoK.{u} H.continuous
    exact Cofiber.rel ⟨_,hK⟩ H.apply_zero H.apply_one
      (fun s => (H.eq_fst s (Set.mem_singleton _)).trans f.point_eq)
  · intro a
    refine Quotient.inductionOn a fun f => ?_
    have hK := intoK.{u} f.hom.continuous
    exact ⟨cls (Y := kified Y) (X := X.val) ⟨⟨_,hK⟩,f.point_eq⟩,rfl⟩

/-- CW tests detect all components by factoring through a CW approximation. -/
lemma detect (X : CW.{u}) (Y : BasedSpace.{u}) [T2Space Y] (p : BasedMap X.val Y)
    (h : ∀ Z : CW.{u}, Bijective (ConnectedLiftSpec.post p Z.val)) :
    IsWeakHomotopyEquivalence p.hom := by
  have w := weakHausdorff_kification (weakHausdorff_of_t2 (A := Y))
  have hy : IsCGWH (kified Y) :=
    ⟨@compactlyGenerated_kification.{u} Y _,w⟩
  obtain ⟨A,q,hq⟩ := basedApproximation _ hy
  let r := (forgetKification Y).comp q
  have hr : IsWeakHomotopyEquivalence r.hom :=
    P202.Topology.weakHomotopyEquivalence_comp _ _ hq (forgetKification_weakEquivalence Y)
  have t (Z : CW.{u}) : Bijective (ConnectedLiftSpec.post r Z.val) := by
    have eq : ConnectedLiftSpec.post r Z.val =
        ConnectedLiftSpec.post (forgetKification Y) Z.val ∘ ConnectedLiftSpec.post q Z.val := by
      funext a
      exact Quotient.inductionOn a fun _ => rfl
    rw [eq]
    exact (forgetBij Z Y).comp ((ConnectedLift.classes q A.property.1 hy Z.val Z.property.2.some).2 hq)
  obtain ⟨a,ha⟩ := (h A).2 (cls r)
  obtain ⟨f,rfl⟩ := Quotient.exists_rep a
  obtain ⟨b,hb⟩ := (t X).2 (cls p)
  obtain ⟨g,rfl⟩ := Quotient.exists_rep b
  change cls (p.comp f) = cls r at ha
  change cls (r.comp g) = cls p at hb
  have fg : cls (f.comp g) = cls (.id X.val) :=
    (h X).1 ((congrArg (pull g Y) ha).trans hb)
  have gf : cls (g.comp f) = cls (.id A.val) :=
    (t A).1 ((congrArg (pull f Y) hb).trans ha)
  have hw : HPi.Spec.weakEquivalence g.hom := by
    apply HWeakLaws.ofHomotopyInverse
    exact ⟨f.hom,⟨(Cofiber.hom fg).some.toHomotopy⟩,⟨(Cofiber.hom gf).some.toHomotopy⟩⟩
  exact (P202.Topology.weakHomotopyEquivalence_homotopic_iff
    (show (r.hom.comp g.hom).Homotopic p.hom from ⟨(Cofiber.hom hb).some.toHomotopy⟩)).mp
      (P202.Topology.weakHomotopyEquivalence_comp _ _ hw hr)


abbrev SX (X : CW.{u}) := Susp X (suspensionCW X)

structure Models (E : Theory.{u}) where
  obj : ℕ → CW.{u}
  a : ∀ n : ℕ, E.H n (obj n)
  bij : ∀ (n : ℕ) X, Bijective (evaluate E n X (obj n) (a n))
  bond : ∀ n, BasedMap (suspension (obj n).val) (obj (n+1)).val
  law : ∀ (n : ℕ), E.pull (↑n+1) (X := SX (obj n)) (bond n) (a (n+1)) =
    E.shift n (obj n) (suspensionCW _) (a n)

lemma models (E : Theory.{u}) : Nonempty (Models E) := by
  choose Y a h using fun n : ℕ => representation E n
  have step (n : ℕ) : ∃ f : BasedMap (suspension (Y n).val) (Y (n+1)).val,
      E.pull (↑n+1) (X := SX (Y n)) f (a (n+1)) =
        E.shift n (Y n) (suspensionCW _) (a n) := by
    obtain ⟨x,hx⟩ := (h (n+1) (SX (Y n))).2 (E.shift n (Y n) (suspensionCW _) (a n))
    obtain ⟨f,rfl⟩ := Quotient.exists_rep x
    exact ⟨f,hx⟩
  choose bond law using step
  exact ⟨Y,a,h,bond,law⟩

variable {E : Theory.{u}} (D : Models E)

def Models.K : SequentialSpectrum.{u} :=
  ⟨⟨fun n => (D.obj n).val,D.bond⟩,fun n => (D.obj n).property.1⟩

lemma Models.suspend (n : ℕ) (X : CW.{u}) (f : BasedMap X.val (D.obj n).val) :
    E.pull (↑n+1) (X := SX X) ((D.bond n).comp (suspMap f)) (D.a (n+1)) =
      E.shift n X (suspensionCW _) (E.pull n f (D.a n)) := by
  rw [E.composition _ (Y := SX (D.obj n)),AddMonoidHom.comp_apply,D.law,E.natural _ f _ (suspensionCW _)]

lemma Models.omega : isOmegaSpectrum D.K := by
  intro n
  let Y := (D.obj (n+1)).val
  let : T2Space Y := (D.obj (n+1)).property.2.some.val.hausdorff
  let : T2Space (Cofiber.loops Y) :=
    (show Topology.IsEmbedding (Path.toContinuousMap : Path Y.point Y.point → C(I,Y)) from
      ⟨⟨rfl⟩,fun _ _ h => Path.ext (congrArg (fun f : C(I,Y) => (f : I → Y)) h)⟩).t2Space
  apply detect (D.obj n) (Cofiber.loops Y) (Cofiber.adj (D.bond n))
  intro X
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b fun f g h => ?_
    have eq := (Cofiber.adjEq ((D.bond n).comp (suspMap f)) ((D.bond n).comp (suspMap g))).mpr h
    have t := congrArg (evaluate E (↑n+1) (SX X) _ (D.a (n+1))) eq
    apply (D.bij n X).1
    apply (E.shift n X (suspensionCW _)).injective
    exact (D.suspend n X f).symm.trans (t.trans (D.suspend n X g))
  · intro a
    refine Quotient.inductionOn a fun g => ?_
    let b := E.pull (↑n+1) (X := SX X) (Y := D.obj (n+1)) (Cofiber.unadj g) (D.a (n+1))
    obtain ⟨c,hc⟩ := (E.shift n X (suspensionCW _)).surjective b
    obtain ⟨z,hz⟩ := (D.bij n X).2 c
    obtain ⟨f,rfl⟩ := Quotient.exists_rep z
    refine ⟨cls f, (Cofiber.adjEq ((D.bond n).comp (suspMap f)) (Cofiber.unadj g)).mp ?_⟩
    apply (D.bij (n+1) (SX X)).1
    exact (D.suspend n X f).trans ((congrArg (E.shift n X (suspensionCW _)) hz).trans hc)


lemma shiftExists (K : SequentialSpectrum.{u}) : Nonempty (ShiftData K) := by
  obtain ⟨i⟩ := stableShiftEquivalence_forward.{u}
  refine ⟨stableShiftEquivalence,i,fun X _ => ObjectProperty.FullSubcategory.ext
    (forward_free X.val),?_⟩
  intro j
  cases j with
  | ofNat n => exact target_eq K n
  | negSucc n =>
    have h : Int.negSucc n + 1 = -(n : ℤ) := by omega
    rw [h]
    apply ObjectProperty.FullSubcategory.ext
    change forwardShift (backwardShift^[n+1] K.obj) = shift (-↑n) K.obj
    rw [iterate_succ_apply']
    cases n <;> rfl

variable {K : SequentialSpectrum.{u}} (d : ShiftData K)

open CategoryTheory.Limits in
def upEquiv (d : ShiftData K) [Preadditive stableCategory.{u}] (j : ℤ) (X : CW.{u}) s :
    M K j X ≃+ M K (j+1) (Susp X s) := by
  let : HasFiniteBiproducts stableCategory.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  let : HasBinaryProducts stableCategory.{u} := by infer_instance
  let : d.e.functor.Additive := d.e.functor.additive_of_preserves_binary_products
  let a := L.mapIso (eqToIso (d.src X s)) ≪≫ d.i.app (F X)
  let b := (d.i.app (levelShift j K)).symm ≪≫ L.mapIso (eqToIso (d.tgt j))
  refine { toEquiv := d.e.fullyFaithfulFunctor.homEquiv.trans
            (a.symm.homFromEquiv.trans b.homToEquiv)
           map_add' := ?_ }
  intro x y
  change (a.hom ≫ d.e.functor.map (x+y)) ≫ b.hom =
    (a.hom ≫ d.e.functor.map x) ≫ b.hom + (a.hom ≫ d.e.functor.map y) ≫ b.hom
  rw [Functor.map_add,Preadditive.comp_add,Preadditive.add_comp]

lemma upStrict (j : ℤ) (X : CW.{u}) s (f : F X ⟶ levelShift j K) :
    d.up j X s (L.map f) =
      L.map (eqToHom (d.src X s) ≫ forwardShiftFunctor.map f ≫ eqToHom (d.tgt j)) := by
  have hi : L.map (forwardShiftFunctor.map f) ≫ (d.i.app _).hom =
      (d.i.app _).hom ≫ d.e.functor.map (L.map f) := d.i.hom.naturality f
  unfold ShiftData.up
  change ((L.map _ ≫ (d.i.app _).hom) ≫ _) ≫ ((d.i.app _).inv ≫ _) = _
  simp only [Category.assoc,← hi,Iso.hom_inv_id_assoc,← L.map_comp]

lemma upNat (j : ℤ) {X Y : CW.{u}} (f : BasedMap X.val Y.val) s t (a : M K j Y) :
    d.up j X s (induced f ≫ a) =
      induced (X := Susp X s) (Y := Susp Y t) (suspMap f) ≫ d.up j Y t a := by
  let g := Exactness.fm f
  let b := Exactness.fm (X := Susp X s) (Y := Susp Y t) (suspMap f)
  have sq : eqToHom (d.src X s) ≫ forwardShiftFunctor.map g ≫
      eqToHom (d.src Y t).symm = b := by
    apply ObjectProperty.hom_ext
    apply (suspensionSpectrumStrictAdjunction (suspension X.val) _).injective
    exact eq_of_heq (level_zero_transport _ _ _)
  have sq' : eqToHom (d.src X s) ≫ forwardShiftFunctor.map g =
      b ≫ eqToHom (d.src Y t) := by rw [← sq]; simp
  have hi : L.map (forwardShiftFunctor.map g) ≫ d.i.hom.app (F Y) =
      d.i.hom.app (F X) ≫ d.e.functor.map (L.map g) := d.i.hom.naturality g
  have z := congrArg L.map sq'
  rw [L.map_comp,L.map_comp] at z
  change d.up _ _ _ (L.map g ≫ a) = L.map b ≫ _
  unfold ShiftData.up
  simp only [Functor.map_comp,Category.assoc,← reassoc_of% hi,reassoc_of% z]


lemma Models.zero (n : ℕ) : (levelShift n D.K).obj.stage 0 = (D.obj n).val :=
  (Exactness.forward D.K D.omega n).2

def Models.rep (n : ℕ) (X : CW.{u}) (f : BasedMap X.val (D.obj n).val) :
    F X ⟶ levelShift n D.K :=
  ⟨suspensionSpectrumExtension ((D.zero n).symm ▸ f)⟩

lemma atLevel (B : SequentialSpectrum.{u}) (h : isOmegaSpectrum B) (X : CW.{u})
    (Y : BasedSpace.{u}) (eq : B.obj.stage 0 = Y) :
    ∃ e : Spaces.Classes X.val Y ≃ (L.obj (F X) ⟶ L.obj B),
      ∀ f : BasedMap X.val Y, e (cls f) =
        L.map (show F X ⟶ B from ⟨suspensionSpectrumExtension (eq.symm ▸ f)⟩) := by
  subst Y
  exact (Triangles.adjunction X.val X.property.2.some).choose_spec B h

lemma Models.positive (n : ℕ) (X : CW.{u}) :
    ∃ e : E.H n X ≃ M D.K n X, ∀ f : BasedMap X.val (D.obj n).val,
      e (E.pull n f (D.a n)) = L.map (D.rep n X f) := by
  obtain ⟨b,h⟩ := atLevel _ (Exactness.forward D.K D.omega n).1 X _ (D.zero n)
  let c := Equiv.ofBijective _ (D.bij n X)
  refine ⟨c.symm.trans b,fun f => ?_⟩
  change b (c.symm (c (cls f))) = _
  rw [Equiv.symm_apply_apply]
  exact h f

def Models.pos (n : ℕ) (X : CW.{u}) := (D.positive n X).choose

lemma Models.all (n : ℕ) (X : CW.{u}) (a : E.H n X) :
    ∃ f : BasedMap X.val (D.obj n).val, E.pull n f (D.a n) = a := by
  obtain ⟨z,hz⟩ := (D.bij n X).2 a
  obtain ⟨f,rfl⟩ := Quotient.exists_rep z
  exact ⟨f,hz⟩

lemma Models.posNat (n : ℕ) {X Y : CW.{u}} (f : BasedMap X.val Y.val) (a : E.H n Y) :
    D.pos n X (E.pull n f a) = induced f ≫ D.pos n Y a := by
  obtain ⟨g,rfl⟩ := D.all n Y a
  unfold Models.pos induced
  rw [← AddMonoidHom.comp_apply,← E.composition,(D.positive n X).choose_spec,
    (D.positive n Y).choose_spec]
  change L.map _ = L.map _ ≫ L.map _
  rw [← L.map_comp]
  apply congrArg L.map
  apply ObjectProperty.hom_ext
  apply (suspensionSpectrumStrictAdjunction X.val _).injective
  have aux {A B : BasedSpace.{u}} (e : B = A) (k : BasedMap Y.val A) :
      (show BasedMap X.val B from e.symm ▸ (k.comp f)) =
        (show BasedMap Y.val B from e.symm ▸ k).comp f := by cases e; rfl
  exact aux (D.zero n) g

lemma Models.repShift (d : ShiftData D.K) (n : ℕ) (X : CW.{u})
    (f : BasedMap X.val (D.obj n).val) :
    eqToHom (d.src X (suspensionCW X)) ≫ forwardShiftFunctor.map (D.rep n X f) ≫
      eqToHom (d.tgt n) = D.rep (n+1) (SX X) ((D.bond n).comp (suspMap f)) := by
  apply ObjectProperty.hom_ext
  apply (suspensionSpectrumStrictAdjunction (suspension X.val) _).injective
  apply eq_of_heq
  refine (level_zero_transport (d.src X _) (d.tgt n) _).trans ?_
  have hc : (levelShift n D.K).obj.stage 1 = (D.obj (n+1)).val :=
    (congrArg (fun B : ConvenientSpectrum.{u} => B.obj.stage 0) (d.tgt n)).trans (D.zero (n+1))
  have hs : HEq ((levelShift n D.K).obj.structureMap 0) (D.bond n) :=
    (iterate_structure D.K.obj n 0).trans
      (Eq.rec (motive := fun k _ => HEq (D.K.obj.structureMap (0+n)) (D.K.obj.structureMap k))
        HEq.rfl (Nat.zero_add n))
  exact (comp_suspMap_heq rfl (D.zero n) hc (eqRec_heq (D.zero n).symm f) hs).trans
    (eqRec_heq (D.zero (n+1)).symm ((D.bond n).comp (suspMap f))).symm

lemma Models.posUp (d : ShiftData D.K) (n : ℕ) (X : CW.{u}) (a : E.H n X) :
    D.pos (n+1) (SX X) (E.shift n X (suspensionCW _) a) =
      d.up n X (suspensionCW _) (D.pos n X a) := by
  obtain ⟨f,rfl⟩ := D.all n X a
  unfold Models.pos
  rw [← D.suspend n X f,(D.positive n X).choose_spec,upStrict,D.repShift d]
  exact (D.positive (n+1) (SX X)).choose_spec _


lemma splitPinch (X : CW.{u}) :
    ∃ p : BasedMap (SX X).val (ends (SX X)).val,
      cls ((fork (X := SX X) (V := SX X) (.id _) (.const _ _)).comp p) = cls (.id _) ∧
      cls ((fork (X := SX X) (V := SX X) (.const _ _) (.id _)).comp p) = cls (.id _) := by
  let A := SX X
  obtain ⟨G,hG⟩ := Cofiber.pinchExists X.val (ends A).val X.property.1
  obtain ⟨H,hH⟩ := Cofiber.pinchExists X.val A.val X.property.1
  let := H
  obtain ⟨p,_,hp⟩ := hG.2 (face A false) (face A true)
  have post (a b : BasedMap A.val A.val) :
      cls ((fork a b).comp p) = cls a * cls b := by
    obtain ⟨q,hq,w⟩ := hH.2 a b
    rw [← hq]
    apply congrArg cls
    apply BasedMap.ext
    apply Cofiber.susInd
    intro t x
    by_cases h : 2 * (t : ℝ) ≤ 1
    · let r : I := ⟨2 * t,by constructor <;> linarith [t.property.1]⟩
      exact (congrArg (fork a b) ((hp x t).1 r rfl)).trans ((w x t).1 r rfl).symm
    · let r : I := ⟨2 * t - 1,by constructor <;> linarith [t.property.2]⟩
      exact (congrArg (fork a b) ((hp x t).2 r rfl)).trans ((w x t).2 r rfl).symm
  refine ⟨p,?_,?_⟩
  · rw [post,hH.1,mul_one]
  · rw [post,hH.1,one_mul]

lemma pullConst (E : Theory.{u}) (j : ℤ) (X : CW.{u}) (a : E.H j X) :
    E.pull j (X := X) (Y := X) (.const _ _) a = 0 := by
  obtain ⟨A,_,_,h⟩ := vertex X
  let f := BasedMap.const X.val A.val
  let g := BasedMap.const A.val X.val
  change E.pull j (g.comp f) a = _
  rw [E.composition,AddMonoidHom.comp_apply,(E.reduced j A h).elim (E.pull j g a) 0,map_zero]

section
variable [Preadditive stableCategory.{u}]

lemma addOnSusp (j : ℤ) (e : ∀ X, E.H j X ≃ M K j X)
    (nat : ∀ {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
      e X (E.pull j f a) = induced f ≫ e Y a)
    (X : CW.{u}) (a b : E.H j (SX X)) :
    e (SX X) (a+b) = e (SX X) a + e (SX X) b := by
  let A := SX X
  let B := ends A
  obtain ⟨P,i,_,hP⟩ := vertex A
  let c := BasedMap.const A.val P.val
  have zero : e A 0 = 0 := by
    have z : e P 0 = 0 := (e P).symm.injective
      ((E.reduced j P hP).elim _ _)
    simpa only [map_zero,z,Limits.comp_zero] using nat c 0
  obtain ⟨p,h₁,h₂⟩ := splitPinch X
  let l := fork (X := A) (V := A) (.id _) (.const _ _)
  let r := fork (X := A) (V := A) (.const _ _) (.id _)
  let u := E.pull j l a
  let v := E.pull j r b
  have hv : E.pull j (face A false) v = 0 := by
    unfold v
    rw [← AddMonoidHom.comp_apply,← E.composition]
    exact pullConst E j A b
  have hu : E.pull j (face A true) u = 0 := by
    unfold u
    rw [← AddMonoidHom.comp_apply,← E.composition]
    exact pullConst E j A a
  have hab : e B (u+v) = e B u + e B v := by
    obtain ⟨_,h⟩ := Exactness.realize Triangles.adjunction (levelShift j K)
    apply (Exactness.wedgeMaps h (fun _ : ULift.{u} Bool => A) (wedgeCW _)).1
    funext k
    rcases k with ⟨k⟩
    change induced (face A k) ≫ e B (u+v) = induced (face A k) ≫ (e B u + e B v)
    rw [Preadditive.comp_add,← nat,← nat,← nat,map_add]
    cases k
    · rw [hv,add_zero,zero,add_zero]
    · rw [hu,zero_add,zero,zero_add]
  have left : E.pull j p u = a := by
    unfold u
    rw [← AddMonoidHom.comp_apply,← E.composition,E.homotopy j _ _ (Cofiber.hom h₁),E.identity]
    rfl
  have right : E.pull j p v = b := by
    unfold v
    rw [← AddMonoidHom.comp_apply,← E.composition,E.homotopy j _ _ (Cofiber.hom h₂),E.identity]
    rfl
  rw [← left,← right,← map_add,nat,hab,Preadditive.comp_add,← nat,← nat]


lemma up_apply (j : ℤ) (X : CW.{u}) s (a : M K j X) :
    upEquiv d j X s a = d.up j X s a := rfl

lemma Models.posAdd (d : ShiftData D.K) (n : ℕ) (X : CW.{u}) (a b : E.H n X) :
    D.pos n X (a+b) = D.pos n X a + D.pos n X b := by
  apply (upEquiv d n X (suspensionCW _)).injective
  rw [map_add (upEquiv d n X (suspensionCW X)),up_apply,up_apply,up_apply,← D.posUp,← D.posUp,← D.posUp,map_add]
  exact addOnSusp (E := E) (K := D.K) (n+1 : ℕ) (D.pos (n+1)) (D.posNat (n+1)) X _ _

def Models.nonneg (d : ShiftData D.K) (j : ℤ) (hj : 0 ≤ j) (X : CW.{u}) :
    E.H j X ≃+ M D.K j X := by
  cases j with
  | ofNat n => exact { toEquiv := D.pos n X, map_add' := D.posAdd d n X }
  | negSucc n => omega

def Models.iso (d : ShiftData D.K) (j : ℤ) (X : CW.{u}) : E.H j X ≃+ M D.K j X :=
  if h : j < 0 then
    ((E.shift j X (suspensionCW _)).trans (Models.iso d (j+1) (SX X))).trans
      (upEquiv d j X (suspensionCW _)).symm
  else D.nonneg d j (le_of_not_gt h) X
termination_by j.natAbs
decreasing_by omega

lemma Models.isoPos (d : ShiftData D.K) (n : ℕ) (X : CW.{u}) (a : E.H n X) :
    D.iso d n X a = D.pos n X a := by
  rw [Models.iso,dite_eq_right (by omega : ¬ (n : ℤ) < 0)]
  rfl

lemma Models.isoUp (d : ShiftData D.K) (j : ℤ) (X : CW.{u}) (a : E.H j X) :
    D.iso d (j+1) (SX X) (E.shift j X (suspensionCW _) a) =
      d.up j X (suspensionCW _) (D.iso d j X a) := by
  by_cases h : j < 0
  · rw [← up_apply,Models.iso.eq_1 D d j X,dite_eq_left h]
    exact ((upEquiv d j X (suspensionCW _)).apply_symm_apply _).symm
  lift j to ℕ using le_of_not_gt h
  rw [D.isoPos]
  exact (D.isoPos d (j+1) (SX X) _).trans (D.posUp d j X a)

lemma Models.isoNat (d : ShiftData D.K) (j : ℤ) {X Y : CW.{u}}
    (f : BasedMap X.val Y.val) (a : E.H j Y) :
    D.iso d j X (E.pull j f a) = induced f ≫ D.iso d j Y a := by
  by_cases h : j < 0
  · apply (upEquiv d j X (suspensionCW _)).injective
    rw [up_apply,up_apply,← D.isoUp,upNat d j f _ (suspensionCW Y),← D.isoUp,
      E.natural j f _ (suspensionCW Y)]
    exact Models.isoNat d (j+1) (X := SX X) (Y := SX Y) (suspMap f) _
  lift j to ℕ using le_of_not_gt h
  rw [D.isoPos,D.isoPos]
  exact D.posNat j f a
termination_by j.natAbs
decreasing_by omega

end

theorem brown : BrownSpec.brown.{u} := by
  intro E
  obtain ⟨D⟩ := models E
  obtain ⟨d⟩ := shiftExists D.K
  let p := Triangles.additive.{u}.choose
  refine ⟨D.K,D.omega,d,p,D.iso d,D.isoNat d,fun j X _ a => D.isoUp d j X a,?_⟩
  intro j A X C f Q s a
  exact (D.isoNat d (j+1) (X := C) (Y := Susp A s) ((collapse f).comp Q.toCone)
    (E.shift j A s a)).trans (congrArg (induced (X := C) (Y := Susp A s)
      ((collapse f).comp Q.toCone) ≫ ·) (D.isoUp d j A a))

end IndexGeometry.TOP05.Brown

