import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Theories
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Compactness
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.StableModels
open JointGeometry.StableModels.Specs JointGeometry.StableExact.Specs
open scoped unitInterval
universe u v
namespace IndexGeometry.TOP05.Exactness
open IndexGeometry.TOP05.Sequential Spaces Cohomology TriangleSpec ExactSpec
set_option maxHeartbeats 800000

abbrev free (X : CW.{u}) := suspensionSpectrumOf (space X)
abbrev maps (F : ConvenientSpectrum.{u}) (X : CW.{u}) := L.obj (free X) ⟶ L.obj F

def Realizes (Y : BasedSpace.{u}) (F : ConvenientSpectrum.{u}) : Prop :=
  ∃ e : ∀ X : CW.{u}, Classes X.val Y ≃ maps F X,
    ∀ {X Z : CW.{u}} (f : BasedMap X.val Z.val) a,
      e X (CofiberSpec.pull f _ a) = induced f ≫ e Z a

lemma atZero (adj : TriangleSpec.adjunction.{u}) (F : ConvenientSpectrum.{u})
    (h : isOmegaSpectrum F) : Realizes (F.obj.stage 0) F := by
  have he (X : CW.{u}) : ∃ e : Classes X.val (F.obj.stage 0) ≃ maps F X,
      ∀ a : BasedMap X.val (F.obj.stage 0),
        e (Quotient.mk _ a) = L.map ⟨suspensionSpectrumExtension a⟩ := by
    obtain ⟨_,ha⟩ := adj X.val X.property.2.some
    exact ha F h
  choose e he using he
  refine ⟨e, ?_⟩
  intro X Z f a
  induction a using Quotient.inductionOn with
  | _ b =>
    change e X (Quotient.mk _ (b.comp f)) = _ ≫ e Z (Quotient.mk _ b)
    rw [he, he]
    unfold induced Sequential.localizeSpectrum L
    erw [← Functor.map_comp]
    apply congrArg stableLocalization.map
    apply ObjectProperty.hom_ext
    exact (suspensionSpectrumStrictAdjunction X.val F.obj).injective rfl

lemma forward (E : ConvenientSpectrum.{u}) (h : isOmegaSpectrum E) (n : ℕ) :
    isOmegaSpectrum (levelShift n E) ∧ (levelShift n E).obj.stage 0 = E.obj.stage n := by
  induction n generalizing E with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    exact ih (forwardLevelShift E) (fun m => h (m+1))

lemma formula (adj : TriangleSpec.adjunction.{u}) : ExactSpec.omega.{u} := by
  intro E h n
  obtain ⟨hF,eq⟩ := forward E h n
  have r := atZero adj _ hF
  rw [eq] at r
  exact r

lemma realize (adj : TriangleSpec.adjunction.{u}) (F : ConvenientSpectrum.{u}) :
    ∃ Y, Realizes Y F := by
  obtain ⟨Q,η,h⟩ := JointGeometry.CWReplacement.telescopeSpectrification.{u}
  obtain ⟨_,_,_,_,ho,hw⟩ := h F
  have hi : IsIso (L.map (η.app F)) := convenientStableEquivalence.Q_inverts _ hw
  obtain ⟨e,he⟩ := atZero adj _ ho
  let i := (asIso (L.map (η.app F))).symm
  refine ⟨_,fun X => (e X).trans ((Iso.refl _).homCongr i),?_⟩
  intro X Z f a
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, he,
    Category.assoc]


section Wedge
variable {J : Type u} (X : J → BasedSpace.{u}) {Y : BasedSpace.{u}}

def glue (b : ∀ i, C(X i,Y)) (h : ∀ i, b i (X i).point = Y.point) :
    BasedMap (wedgeSpace X) Y := by
  let g : PUnit ⊕ (Σ i, X i) → Y := Sum.elim (fun _ => Y.point) (fun p => b p.1 p.2)
  have hg : ∀ a c, wedgeRel X a c → g a = g c := by
    rintro _ _ ⟨i,rfl,rfl⟩
    exact h i
  exact ⟨⟨Quot.lift g hg, continuous_quot_lift hg
    (continuous_const.sumElim (continuous_sigma fun i => (b i).continuous))⟩,rfl⟩

lemma wedgeClasses (Y : BasedSpace.{u}) :
    Function.Bijective (fun a : Classes (wedgeSpace X) Y => fun i =>
      CofiberSpec.pull (wedgeInclusion X i) Y a) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ f =>
    induction b using Quotient.inductionOn with | _ g =>
    intro h
    let H i := (Cofiber.hom (a := f.comp (wedgeInclusion X i))
      (b := g.comp (wedgeInclusion X i)) (congrFun h i)).some
    let Z : BasedSpace.{u} := based C(I,Y) (ContinuousMap.const _ Y.point)
    let m (i : J) : C(X i,Z) := ((H i).toContinuousMap.comp
      (⟨Prod.swap, continuous_swap⟩ : C(X i × I,I × X i))).curry
    have hm (i : J) : m i (X i).point = Z.point := by
      apply ContinuousMap.ext
      intro t
      exact ((H i).eq_fst t (Set.mem_singleton _)).trans (f.comp (wedgeInclusion X i)).point_eq
    let k := glue X (Y := Z) m hm
    let kk : C(wedgeSpace X,C(I,Y)) := k.hom
    let K : C(I × wedgeSpace X,Y) := ⟨fun p => kk p.2 p.1,
      (continuous_eval.comp ((kk.continuous.comp continuous_snd) |>.prodMk continuous_fst))⟩
    apply Cofiber.rel K
    · intro x
      induction x using Quot.ind with
      | _ z => cases z with
        | inl => exact f.point_eq.symm
        | inr p => exact (H p.1).map_zero_left p.2
    · intro x
      induction x using Quot.ind with
      | _ z => cases z with
        | inl => exact g.point_eq.symm
        | inr p => exact (H p.1).map_one_left p.2
    · intro t
      rfl
  · intro a
    refine ⟨CofiberSpec.cls (glue X (fun i => (Quotient.out (a i)).hom)
      (fun i => (Quotient.out (a i)).point_eq)),?_⟩
    funext i
    exact Quotient.out_eq (a i)
end Wedge

abbrev fmap {X Y : Objects.{u}} (f : BasedMap X.val Y.val) :=
  L.map (freeMap (X := X) (Y := Y) f)

lemma fmapId (X : Objects.{u}) : fmap (X := X) (Y := X) (.id X.val) =
    𝟙 (L.obj (suspensionSpectrumOf X)) := by
  refine Eq.trans (congrArg L.map ?_) (L.map_id _)
  apply ObjectProperty.hom_ext
  exact (suspensionSpectrumStrictAdjunction X.val _).injective rfl

lemma fmapComp {A X Y : Objects.{u}} (f : BasedMap A.val X.val) (g : BasedMap X.val Y.val) :
    fmap (X := A) (Y := Y) (g.comp f) =
      fmap (X := A) (Y := X) f ≫ fmap (X := X) (Y := Y) g := by
  refine Eq.trans (congrArg L.map ?_) (L.map_comp _ _)
  apply ObjectProperty.hom_ext
  exact (suspensionSpectrumStrictAdjunction A.val _).injective rfl

lemma fmapHt {X Y : Objects.{u}} {f g : BasedMap X.val Y.val}
    (h : f.hom.HomotopicRel g.hom {X.val.point}) :
    fmap (X := X) (Y := Y) f = fmap (X := X) (Y := Y) g :=
  localized_maps_eq_of_homotopy (suspensionSpectrumExtensionHomotopy h.some)

lemma induceHt {X Y : CW.{u}} {f g : BasedMap X.val Y.val}
    (h : f.hom.HomotopicRel g.hom {X.val.point}) : induced f = induced g :=
  fmapHt (X := space X) (Y := space Y) h

lemma wedgeMaps {F : ConvenientSpectrum.{u}} {Y : BasedSpace.{u}} (r : Realizes Y F)
    {J : Type u} (X : J → CW.{u}) (w : IsObject (bouquet fun i => (X i).val)) :
    Function.Bijective (fun a : maps F ⟨_,w⟩ => fun i =>
      induced (X := X i) (Y := ⟨_,w⟩) (wedgeInclusion (fun k => (X k).val) i) ≫ a) := by
  obtain ⟨e,he⟩ := r
  apply ((e ⟨_,w⟩).bijective.of_comp_iff _).mp
  let q := Equiv.piCongrRight (fun i => e (X i))
  convert q.bijective.comp (wedgeClasses (fun i => (X i).val) Y) using 1
  funext a i
  exact (he (X := X i) (Z := ⟨_,w⟩) (wedgeInclusion (fun k => (X k).val) i) a).symm

lemma reducedMaps {F : ConvenientSpectrum.{u}} {Y : BasedSpace.{u}} (r : Realizes Y F)
    (X : CW.{u}) (h : Subsingleton X.val) : Subsingleton (maps F X) := by
  obtain ⟨e,_⟩ := r
  have : Subsingleton (Classes X.val Y) := by
    constructor
    intro a b
    induction a using Quotient.inductionOn with | _ f =>
    induction b using Quotient.inductionOn with | _ g =>
    apply congrArg (CofiberSpec.cls (X := X.val) (Y := Y))
    apply BasedMap.ext
    intro x
    rw [h.elim x X.val.point,f.point_eq,g.point_eq]
  exact (e X).symm.injective.subsingleton

theorem omega : ExactSpec.omega.{u} := formula Triangles.adjunction

lemma freeSusp (X : CW.{u}) (s : IsObject (suspension X.val)) :
    ∃ i : free (Susp X s) ≅ convenientSuspension (free X), ∀ x, i.hom.hom.level 0 x = x := by
  obtain ⟨_,_,_,i,_,h,_⟩ := Triangles.freeCofiber (X := space X) (Y := space X) (.id _)
  exact ⟨i,h⟩

def si (X : CW.{u}) (s : IsObject (suspension X.val)) := (freeSusp X s).choose

abbrev fm {X Y : CW.{u}} (f : BasedMap X.val Y.val) :=
  freeMap (X := space X) (Y := space Y) f

lemma siNat {X Y : CW.{u}} (f : BasedMap X.val Y.val) s t :
    fm (X := Susp X s) (Y := Susp Y t) (suspMap f) ≫ (si Y t).hom =
      (si X s).hom ≫ convenientSuspendedMap (fm f) := by
  apply ObjectProperty.hom_ext
  apply Triangles.free_ext
  intro x
  change (si Y t).hom.hom.level 0 (suspMap f x) =
    (suspMap f) ((si X s).hom.hom.level 0 x)
  exact ((freeSusp Y t).choose_spec _).trans (congrArg (suspMap f).hom ((freeSusp X s).choose_spec x).symm)

section
variable [Preadditive stableCategory.{u}]
open Triangles (out)

lemma coneOut {A X C : CW.{u}} (f : BasedMap A.val X.val) (D : ConeModel f C)
    (s : IsObject (suspension A.val)) :
    let i := induced (X := X) (Y := C) (D.fromCone.comp (coneInclusion f))
    let d := induced (X := C) (Y := Susp A s) ((collapse f).comp D.toCone) ≫ L.map (si A s).hom
    out (induced f) i ∧ out i d ∧ out d (L.map (convenientSuspendedMap (fm f))) := by
  obtain ⟨hc,p,hp,a,c,ha,hi,hd⟩ := Triangles.freeCofiber (X := space A) (Y := space X) f
  have ep : p = collapse f := by
    apply BasedMap.ext
    exact Cofiber.coneInd f hp.1 hp.2
  subst p
  have ea : a.hom = (si A s).hom := by
    apply ObjectProperty.hom_ext
    exact Triangles.free_ext (fun x => (ha x).trans ((freeSusp A s).choose_spec x).symm)
  rw [ea] at hd
  let B : Objects := ⟨mappingCone f,hc⟩
  let u := fmap (X := space C) (Y := B) D.toCone
  let v := fmap (X := B) (Y := space C) D.fromCone
  have uv : u ≫ v = 𝟙 _ := (fmapComp (A := space C) (X := B) (Y := space C) _ _).symm.trans
    ((fmapHt (X := space C) (Y := space C) D.left).trans (fmapId _))
  have vu : v ≫ u = 𝟙 _ := (fmapComp (A := B) (X := space C) (Y := B) _ _).symm.trans
    ((fmapHt (X := B) (Y := B) D.right).trans (fmapId _))
  have hu : IsIso u := ⟨v,uv,vu⟩
  let k := u ≫ L.map c.hom
  let i := induced (X := X) (Y := C) (D.fromCone.comp (coneInclusion f))
  let d := induced (X := C) (Y := Susp A s) ((collapse f).comp D.toCone)
  have wi : i ≫ k = 𝟙 _ ≫ L.map (convenientCofiberInclusion (fm f)) := by
    rw [Category.id_comp,show i = fmap (X := space X) (Y := B) (coneInclusion f) ≫ v from
      fmapComp (A := space X) (X := B) (Y := space C) _ _]
    unfold k
    rw [Category.assoc,← Category.assoc v,vu,Category.id_comp]
    exact (L.map_comp _ _).symm.trans (congrArg L.map hi)
  have wd : d ≫ L.map (si A s).hom = k ≫ L.map (convenientBoundary (fm f)) := by
    rw [show d = u ≫ fmap (X := B) (Y := space (Susp A s)) (collapse f) from
      fmapComp (A := space C) (X := B) (Y := space (Susp A s)) _ _]
    unfold k
    rw [Category.assoc,Category.assoc]
    exact congrArg (u ≫ ·) ((L.map_comp _ _).symm.trans
      ((congrArg L.map hd).trans (L.map_comp _ _)))
  have wd' := (Category.comp_id _).trans wd
  have ws := (Category.comp_id (L.map (convenientSuspendedMap (fm f)))).trans (Category.id_comp _).symm
  obtain ⟨h₁,h₂,h₃⟩ := Triangles.mappingOut (fm f)
  have hk : IsIso k := by unfold k; infer_instance
  exact ⟨(Triangles.out_iff (IsIso.id _) (IsIso.id _) hk
    ((Category.comp_id (induced f)).trans (Category.id_comp _).symm) wi).mpr h₁,
    (Triangles.out_iff (IsIso.id _) hk (IsIso.id _) wi wd').mpr h₂,
    (Triangles.out_iff hk (IsIso.id _) (IsIso.id _) wd' ws).mpr h₃⟩
end

section
variable [Preadditive stableCategory.{u}]
abbrev M (E : ConvenientSpectrum.{u}) (j : ℤ) (X : CW.{u}) := maps (levelShift j E) X
abbrev SM (E : ConvenientSpectrum.{u}) (j : ℤ) (X : CW.{u}) :=
  L.obj (convenientSuspension (free X)) ⟶ L.obj (levelShift (j+1) E)

def pre {A B T : stableCategory.{u}} (f : A ⟶ B) : (B ⟶ T) →+ (A ⟶ T) where
  toFun a := f ≫ a
  map_zero' := Limits.comp_zero
  map_add' := Preadditive.comp_add _ _ _ _

def preIso {A B T : stableCategory.{u}} (f : A ≅ B) : (B ⟶ T) ≃+ (A ⟶ T) where
  toFun a := f.hom ≫ a
  invFun a := f.inv ≫ a
  left_inv a := f.inv_hom_id_assoc a
  right_inv a := f.hom_inv_id_assoc a
  map_add' := Preadditive.comp_add _ _ _ _

variable (E : ConvenientSpectrum.{u})
  (H : ℤ → CW.{u} → AddCommGrpCat.{u}) (e : ∀ j X, H j X ≃+ M E j X)
  (S : ∀ j X, M E j X ≃+ SM E j X)
  (nat : ∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
    S j X (induced f ≫ a) = L.map (convenientSuspendedMap (fm f)) ≫ S j Y a)

def res (j : ℤ) {X Y : CW.{u}} (f : BasedMap X.val Y.val) : H j Y →+ H j X :=
  (e j X).symm.toAddMonoidHom.comp ((pre (induced f)).comp (e j Y).toAddMonoidHom)

lemma evalRes (j : ℤ) {X Y : CW.{u}} (f : BasedMap X.val Y.val) (a : H j Y) :
    e j X (res E H e j f a) = induced f ≫ e j Y a :=
  (e j X).apply_symm_apply _

def sh (j : ℤ) (X : CW.{u}) s : H j X ≃+ H (j+1) (Susp X s) :=
  (((e j X).trans (S j X)).trans (preIso (L.mapIso (si X s)))).trans (e _ _).symm

lemma evalSh (j : ℤ) (X : CW.{u}) s (a : H j X) :
    e (j+1) (Susp X s) (sh E H e S j X s a) =
      L.map (si X s).hom ≫ S j X (e j X a) :=
  (e _ _).apply_symm_apply _

include nat in
def graded : GradedFunctor.{u} where
  H := H
  pull := fun j _ _ f => res E H e j f
  identity j X := by
    ext a
    apply (e j X).injective
    rw [evalRes, show induced (X := X) (Y := X) (.id _) = 𝟙 _ from fmapId (space X),
      Category.id_comp]
    rfl
  composition j X Y Z f g := by
    ext a
    apply (e j X).injective
    rw [AddMonoidHom.comp_apply,evalRes,evalRes,evalRes,
      show induced (g.comp f) = induced f ≫ induced g from
        fmapComp (A := space X) (X := space Y) (Y := space Z) f g,Category.assoc]
  homotopy j X Y f g h := by
    ext a
    apply (e j X).injective
    rw [evalRes,evalRes,induceHt h]
  reduced j X h := by
    obtain ⟨_,r⟩ := realize Triangles.adjunction (levelShift j E)
    let := reducedMaps r X h
    exact (e j X).injective.subsingleton
  shift := sh E H e S
  natural j X Y f s t a := by
    apply (e (j+1) (Susp X s)).injective
    rw [evalSh,evalRes,evalRes,evalSh,nat,← Category.assoc,← Category.assoc]
    exact congrArg (· ≫ S j Y (e j Y a))
      ((L.map_comp _ _).symm.trans ((congrArg L.map (siNat f s t).symm).trans (L.map_comp _ _)))

omit [Preadditive stableCategory.{u}] in
lemma transfer {U V W : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    {A B C : Type v} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (a : U ≃+ A) (b : V ≃+ B) (c : W ≃+ C)
    {f : U →+ V} {g : V →+ W} {i : A → B} {k : B → C}
    (ex : Function.Exact i k) (hf : ∀ x, b (f x) = i (a x))
    (hg : ∀ y, c (g y) = k (b y)) : ExactAt f g := by
  intro y
  rw [← c.injective.eq_iff, map_zero,hg,ex]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨a.symm z,b.injective ?_⟩
    rw [hf,AddEquiv.apply_symm_apply,hz]
  · rintro ⟨x,rfl⟩
    exact ⟨a x,(hf x).symm⟩


include nat in
def theory : Cohomology.Theory.{u} where
  toGradedFunctor := graded E H e S nat
  cofiber j A X C f D s := by
    let i := D.fromCone.comp (coneInclusion f)
    let d := (collapse f).comp D.toCone
    let b := boundary (graded E H e S nat) j D s
    have hb (a : H j A) : e (j+1) C (b a) =
        (induced (X := C) (Y := Susp A s) d ≫ L.map (si A s).hom) ≫ S j A (e j A a) := by
      change e (j+1) C (res E H e (j+1) (X := C) (Y := Susp A s) d (sh E H e S j A s a)) = _
      rw [evalRes,evalSh,Category.assoc]
    obtain ⟨h₁,h₂,h₃⟩ := coneOut f D s
    refine ⟨transfer (e j C) (e j X) (e j A) (h₁ (L.obj (levelShift j E)))
      (evalRes E H e j (X := X) (Y := C) i) (evalRes E H e j f), ?_, ?_⟩
    · refine transfer ((e j X).trans (S j X)) ((e j A).trans (S j A)) (e (j+1) C)
        (h₃ (L.obj (levelShift (j+1) E))) ?_ hb
      intro x
      exact (congrArg (S j A) (evalRes E H e j f x)).trans (nat j f _)
    · exact transfer ((e j A).trans (S j A)) (e (j+1) C) (e (j+1) X)
        (h₂ (L.obj (levelShift (j+1) E))) hb (evalRes E H e (j+1) (X := X) (Y := C) i)
  wedge j J X w := by
    obtain ⟨_,r⟩ := realize Triangles.adjunction (levelShift j E)
    let q := Equiv.piCongrRight fun i => (e j (X i)).toEquiv
    apply (q.bijective.of_comp_iff' _).mp
    convert (wedgeMaps r X w).comp (e j ⟨_,w⟩).bijective using 1 <;> try rfl
    apply heq_of_eq
    funext a i
    exact evalRes E H e j (X := X i) (Y := ⟨_,w⟩) (wedgeInclusion (fun k => (X k).val) i) a

lemma smallModel (F : ConvenientSpectrum.{u}) (X : CW.{u}) :
    ∃ G : AddCommGrpCat.{u}, Nonempty (G ≃+ maps F X) := by
  obtain ⟨Y,e,_⟩ := realize Triangles.adjunction F
  let := (e X).addCommGroup
  exact ⟨AddCommGrpCat.of (Classes X.val Y), ⟨(e X).addEquiv⟩⟩
end

theorem cohomological : ExactSpec.cohomological.{u} := by
  obtain ⟨p,s,hs,_⟩ := JointGeometry.StableExact.representedCofiberExact.{u}
  let := p
  refine ⟨p,fun E => ?_⟩
  choose H e using fun j X => smallModel (levelShift j E) X
  let a := fun j X => (e j X).some
  exact ⟨theory E H a (fun j X => s (free X) E j)
    (fun j _ _ f x => hs (fm f) E j x), a, fun j _ _ f x => evalRes E H a j f x⟩

open CategoryTheory.Limits
open Triangles (out P)
section
variable [Preadditive stableCategory.{u}]
variable {A B C : stableCategory.{u}} {f : A ⟶ B} {g : B ⟶ C}

/-- Test the weak cokernel against a cone inclusion for a strict model of f. -/
lemma bothWays (h : out f g) (T : stableCategory.{u}) :
    Function.Exact (fun a : T ⟶ A => a ≫ f) (fun b : T ⟶ B => b ≫ g) := by
  have fg : f ≫ g = 0 := (h C g).mpr ⟨𝟙 C,Category.comp_id _⟩
  intro b
  change b ≫ g = 0 ↔ ∃ a, a ≫ f = b
  constructor
  · intro hb
    obtain ⟨X,Y,i,s,t,hi⟩ := Triangles.strictRepresentative f
    let q := L.map (convenientCofiberInclusion i)
    obtain ⟨ho,hin⟩ := (Triangles.exactness inferInstance i).1 T
    have iq : L.map i ≫ q = 0 :=
      ((Triangles.exactness inferInstance i).1 _).1 q |>.mpr ⟨𝟙 _, Category.comp_id _⟩
    rw [hi,Category.assoc,Category.assoc] at iq
    have ft : f ≫ t.hom ≫ q = 0 := (cancel_epi s.hom).mp (by rw [iq,comp_zero])
    obtain ⟨z,hz⟩ := (h _ _).mp ft
    have bq : (b ≫ t.hom) ≫ q = 0 := by
      rw [Category.assoc,← hz,← Category.assoc,hb,zero_comp]
    obtain ⟨a,ha⟩ := (hin _).mp bq
    refine ⟨a ≫ s.hom,(cancel_mono t.hom).mp ?_⟩
    rw [Category.assoc,Category.assoc,← hi]
    exact ha
  · rintro ⟨a,rfl⟩
    rw [Category.assoc,fg,comp_zero]

lemma mapOut (h : out f g) {F R : stableCategory.{u} ⥤ stableCategory.{u}} (a : F ⊣ R) :
    out (F.map f) (F.map g) := by
  intro T b
  change F.map f ≫ b = 0 ↔ ∃ c, F.map g ≫ c = b
  have z (X : stableCategory.{u}) : a.homEquiv X T 0 = 0 := by
    rw [a.homEquiv_unit]
    let : HasFiniteBiproducts stableCategory.{u} := JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
    have : R.IsRightAdjoint := ⟨_,⟨a⟩⟩
    have : R.PreservesZeroMorphisms := by infer_instance
    rw [R.map_zero,comp_zero]
  rw [← (a.homEquiv A T).injective.eq_iff,z,a.homEquiv_naturality_left,h]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨(a.homEquiv C T).symm c,(a.homEquiv B T).injective ?_⟩
    rw [a.homEquiv_naturality_left,Equiv.apply_symm_apply]
    exact hc
  · rintro ⟨c,rfl⟩
    exact ⟨a.homEquiv C T c,(a.homEquiv_naturality_left g c).symm⟩

lemma piExact (h : out f g) (j : ℤ) :
    Function.Exact ((P j).map f) ((P j).map g) := by
  obtain ⟨x,hx⟩ := Triangles.repAll.{u} j
  intro b
  obtain ⟨y,rfl⟩ := (hx B).2 b
  have zero (Z : stableCategory.{u}) : (P j).map (0 : L.obj
      (convenientShift j Triangles.sphereSeq) ⟶ Z) x = 0 := by
    obtain ⟨z,hz⟩ := (hx Z).2 0
    change (P j).map z x = 0 at hz
    rw [← show z ≫ 0 = (0 : _ ⟶ Z) from comp_zero,Functor.map_comp,
      ConcreteCategory.comp_apply,hz,map_zero]
  change (P j).map g ((P j).map y x) = 0 ↔ ∃ a, (P j).map f a = (P j).map y x
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← zero C,(hx C).1.eq_iff,bothWays h]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨(P j).map a x, by rw [Functor.map_comp]; rfl⟩
  · rintro ⟨a,ha⟩
    obtain ⟨z,rfl⟩ := (hx A).2 a
    refine ⟨z,(hx B).1 ?_⟩
    change (P j).map (z ≫ f) x = _
    rw [Functor.map_comp]
    exact ha
end

section
open scoped Classical
variable (F : stableCategory.{u} ⥤ stableCategory.{u}) [F.IsLeftAdjoint]

lemma wedgeF {J : Type u} (X : J → CW.{u}) (w : IsObject (bouquet fun i => (X i).val))
    (Z : stableCategory.{u}) :
    Function.Bijective (fun a : F.obj (L.obj (free ⟨_,w⟩)) ⟶ Z => fun i =>
      F.map (induced (X := X i) (Y := ⟨_,w⟩) (wedgeInclusion (fun k => (X k).val) i)) ≫ a) := by
  let a := Adjunction.ofIsLeftAdjoint F
  let q := Equiv.piCongrRight fun i => a.homEquiv (L.obj (free (X i))) Z
  apply (q.bijective.of_comp_iff' _).mp
  have hw (T : stableCategory.{u}) : Function.Bijective
      (fun b : L.obj (free ⟨_,w⟩) ⟶ T => fun i =>
        induced (X := X i) (Y := ⟨_,w⟩) (wedgeInclusion (fun k => (X k).val) i) ≫ b) := by
    obtain ⟨G,rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective T
    exact wedgeMaps (realize Triangles.adjunction G).choose_spec X w
  convert (hw _).comp (a.homEquiv (L.obj (free ⟨_,w⟩)) Z).bijective using 1
  funext b i
  exact a.homEquiv_naturality_left _ _

def wedgeColim {J : Type u} (X : J → CW.{u}) (w : IsObject (bouquet fun i => (X i).val)) :
    IsColimit (Cofan.mk (F.obj (L.obj (free ⟨_,w⟩))) (fun i =>
      F.map (induced (X := X i) (Y := ⟨_,w⟩) (wedgeInclusion (fun k => (X k).val) i)))) :=
  Cofan.IsColimit.mk _ (fun s => ((wedgeF F X w s.pt).2 s.inj).choose)
    (fun s i => congrFun ((wedgeF F X w s.pt).2 s.inj).choose_spec i)
    (fun s _ h => (wedgeF F X w s.pt).1 ((funext h).trans
      ((wedgeF F X w s.pt).2 s.inj).choose_spec.symm))

abbrev G (j : ℤ) := F ⋙ P j
abbrev SuspensionLaw := ∀ j : ℤ, L ⋙ G F j ≅
  JointGeometry.StableModels.SuspensionGeometry.Specs.suspensionFunctor ⋙ L ⋙ G F (j+1)

variable (shf : SuspensionLaw F)

def covariant : Homology.GradedFunctor.{u} where
  H j X := (G F j).obj (L.obj (free X))
  push j _ _ f := ((G F j).map (induced f)).hom
  identity j X := by
    rw [show induced (X := X) (Y := X) (.id _) = 𝟙 _ from fmapId (space X),CategoryTheory.Functor.map_id]
    rfl
  composition j X Y Z f g := by
    rw [show induced (g.comp f) = induced f ≫ induced g from
        fmapComp (A := space X) (X := space Y) (Y := space Z) f g,Functor.map_comp]
    rfl
  homotopy j X Y f g h := by rw [induceHt h]
  reduced j X h := by
    have : Preadditive stableCategory.{u} := Triangles.additive.choose
    let Z := F.obj (L.obj (free X))
    have u : Subsingleton (Z ⟶ Z) := by
      let a := Adjunction.ofIsLeftAdjoint F
      obtain ⟨T,ht⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective
        (F.rightAdjoint.obj Z)
      have hs : Subsingleton (L.obj (free X) ⟶ F.rightAdjoint.obj Z) := by
        rw [← ht]
        exact reducedMaps (realize Triangles.adjunction T).choose_spec X h
      exact (a.homEquiv _ Z).injective.subsingleton
    obtain ⟨x,hx⟩ := Triangles.repAll.{u} j
    have : Subsingleton (L.obj (convenientShift j Triangles.sphereSeq) ⟶ Z) :=
      ⟨fun b c => by
        have hz : 𝟙 Z = 0 := u.elim _ _
        rw [← Category.comp_id b,← Category.comp_id c,hz,comp_zero,comp_zero]⟩
    exact (hx Z).2.subsingleton
  shift j X s := ((shf j).app (free X) ≪≫
    (G F (j+1)).mapIso (L.mapIso (si X s)).symm).addCommGroupIsoToAddEquiv
  natural j X Y f s t a := by
    let U := G F (j+1)
    have h : L.map (convenientSuspendedMap (fm f)) ≫ L.map (si Y t).inv =
        L.map (si X s).inv ≫ induced (X := Susp X s) (Y := Susp Y t) (suspMap f) := by
      have q := (L.map_comp _ _).symm.trans ((congrArg L.map (siNat f s t)).trans (L.map_comp _ _))
      apply (cancel_epi (L.map (si X s).hom)).mp
      rw [← Category.assoc,← q,Category.assoc,← Functor.map_comp,Iso.hom_inv_id,CategoryTheory.Functor.map_id,
        Category.comp_id,← Category.assoc,← Functor.map_comp,Iso.hom_inv_id,CategoryTheory.Functor.map_id,Category.id_comp]
    have hn : (G F j).map (induced f) ≫ (shf j).hom.app (free Y) =
        (shf j).hom.app (free X) ≫ U.map (L.map (convenientSuspendedMap (fm f))) :=
      (shf j).hom.naturality (fm f)
    suffices eq : (G F j).map (induced f) ≫ (shf j).hom.app (free Y) ≫ U.map (L.map (si Y t).inv) =
        ((shf j).hom.app (free X) ≫ U.map (L.map (si X s).inv)) ≫
          U.map (induced (X := Susp X s) (Y := Susp Y t) (suspMap f)) from
      ConcreteCategory.congr_hom eq a
    erw [← Category.assoc,hn,Category.assoc,← U.map_comp,h,U.map_comp,Category.assoc]
    rfl

lemma exactG {A B C : stableCategory.{u}} {f : A ⟶ B} {g : B ⟶ C}
    [Preadditive stableCategory.{u}] (h : out f g) (j : ℤ) :
    Function.Exact ((G F j).map f) ((G F j).map g) :=
  piExact (mapOut h (Adjunction.ofIsLeftAdjoint F)) j

def homTheory : Homology.Theory.{u} where
  toGradedFunctor := covariant F shf
  cofiber j A X C f D s := by
    let := Triangles.additive.{u}.choose
    obtain ⟨h₁,h₂,h₃⟩ := coneOut f D s
    let d := induced (X := C) (Y := Susp A s) ((collapse f).comp D.toCone)
    let U := G F (j+1)
    let l := (shf j).app (free A)
    let r := (shf j).app (free X)
    let b := Homology.boundary (covariant F shf) j D s
    have hb (x : U.obj (L.obj (free C))) :
        l.hom (b x) = U.map (d ≫ L.map (si A s).hom) x := by
      change l.hom ((U.map (L.map (si A s).hom) ≫ l.inv) (U.map d x)) = _
      erw [← ConcreteCategory.comp_apply,Category.assoc,l.inv_hom_id,Category.comp_id,
        U.map_comp]
      rfl
    refine ⟨exactG F h₁ j,?_,?_⟩
    · exact transfer (AddEquiv.refl _) (AddEquiv.refl _) l.addCommGroupIsoToAddEquiv
        (exactG F h₂ (j+1)) (fun _ => rfl) hb
    · exact transfer (AddEquiv.refl _) l.addCommGroupIsoToAddEquiv r.addCommGroupIsoToAddEquiv
        (exactG F h₃ (j+1)) hb (fun x => ConcreteCategory.congr_hom
          ((shf j).hom.naturality (fm f)) x)
  wedge j J X w := Compactness.piCoproduct (wedgeColim F X w) j
end

open TheoriesSpec ConvolutionSpec OrthogonalComparison OrthogonalSpec MonoidalCategory
open HomotopicalAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section
variable (p : Presentation.{u})
lemma closedDay : letI := p.strict; letI := p.sym; Nonempty (MonoidalClosed Sp.{u}) := by
  let := p.strict
  let := p.sym
  refine ⟨⟨fun B => ?_⟩⟩
  let e : ∀ A C : Sp.{u}, ((tensorRight B).obj A ⟶ C) ≃ (A ⟶ Convolution.obj (Convolution.internal B C)) :=
    fun A C => (Convolution.dayEquiv (p.d A B)).trans
      (Convolution.endEquiv (Convolution.internal B C)).symm
  have nat (X A C : Sp.{u}) (f : X ⟶ A) (g : (tensorRight B).obj A ⟶ C) :
      e X C ((tensorRight B).map f ≫ g) = f ≫ e A C g := by
    apply Map.ext; funext a; apply BasedMap.ext; intro x
    apply Convolution.sectionExt
    intro b y
    have h := p.maps f (𝟙 B) a b x y
    rw [tensorHom_id] at h
    exact congrArg ((show Map (A ⊗ B) C from g).level _) h
  let a := Adjunction.adjunctionOfEquivRight (F := tensorRight B) e nat
  exact ⟨_,a.ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight B).symm⟩

lemma tensorAdjoint : letI := p.derived
    ∀ Z : Ho.{u}, (tensorLeft Z).IsLeftAdjoint := by
  let := p.model
  let := p.strict
  let := p.sym
  let := (closedDay p).some
  let := p.closedCof
  let := p.derived
  let := p.descent
  have loc : orthQ.{u}.IsLocalization (weakEquivalences Sp) := by
    rw [p.weak_eq]
    infer_instance
  let K := CofibrantObject.ι ⋙ orthQ.{u}
  let := Localization.essSurj K (weakEquivalences (CofibrantObject Sp))
  intro Z
  obtain ⟨R,a,_⟩ := DerivedSmash.derivePair orthQ
    (DerivedSmash.boxOfDay p.weak_eq p.cof_eq p.d p.maps) (K.objPreimage Z)
  exact ⟨R,⟨a.ofNatIsoLeft ((tensoringLeft _).mapIso (K.objObjPreimageIso Z))⟩⟩

def smashF (E : ConvenientSpectrum.{u}) : stableCategory.{u} ⥤ stableCategory.{u} :=
  letI := p.derived
  let e := p.comparison
  e.functor ⋙ tensorLeft (e.functor.obj (L.obj E)) ⋙ e.inverse

lemma smashAdj (E : ConvenientSpectrum.{u}) : (smashF p E).IsLeftAdjoint := by
  let := p.derived
  let := tensorAdjoint p (p.comparison.functor.obj (L.obj E))
  unfold smashF
  infer_instance

def comparePi (j : ℤ) : p.comparison.inverse ⋙ P j ≅ TheoriesSpec.homotopy j :=
  Localization.liftNatIso orthQ orthWeak (orthQ ⋙ p.comparison.inverse ⋙ P j)
    (orthQ ⋙ TheoriesSpec.homotopy j) _ _
    (Functor.isoWhiskerRight p.restricts.some (P j) ≪≫
      Functor.isoWhiskerLeft OrthogonalSpec.restriction (Triangles.πfac j) ≪≫
      (Theories.homotopyOnRepresentative j).symm)
end

open LevelSpec
open JointGeometry.StableModels.SuspensionGeometry.Specs
abbrev circleObj : Objects.{u} := ⟨SpaceBridge.circle, by
  change IsCGWH (based (ULift.{u} (Spaces.sphere 1)) _)
  have : CompactSpace (Spaces.sphere 1) := by
    change CompactSpace (P202.Cellular.Sphere (1+1))
    infer_instance
  have : T2Space (Spaces.sphere 1) := by
    change T2Space (P202.Cellular.Sphere (1+1))
    infer_instance
  exact ⟨inferInstanceAs (UCompactlyGeneratedSpace.{u} (ULift.{u} (Spaces.sphere 1))),
    @weakHausdorff_of_t2.{u,u} (ULift.{u} (Spaces.sphere 1)) _ _⟩⟩

abbrev K := Enriched.F circleObj.{u} 0

lemma circleLift {X Y : Sp.{u}} {p : X ⟶ Y} (hp : (fib orth ⊓ weak orth) p)
    (b : BasedMap circleObj.val (Y.val.level 0)) :
    ∃ l : BasedMap circleObj.val (X.val.level 0), (orth.map p 0).comp l = b := by
  obtain ⟨q,hq,hb,hf,_⟩ := sphereComparison.{0} 0
  let e : Spaces.sphere 1 ≃ₜ circleObj.{u}.val := Homeomorph.ulift.symm
  let r : C(Disk 1,circleObj.{u}.val) := ⟨e ∘ q,e.continuous.comp q.continuous⟩
  have hr : Topology.IsQuotientMap r := e.isQuotientMap.comp hq
  have rb (z : Disk 1) : r z = circleObj.val.point ↔ z ∈ P202Specs.Topology.CubeBoundary 1 :=
    e.injective.eq_iff.trans (hb z)
  obtain ⟨m,hm,hm'⟩ := StableModel.diskTest LevelModel.orthConcrete hp 0 1
    (ContinuousMap.const _ (X.val.level 0).point) (b.hom.comp r) (by
      apply ContinuousMap.ext
      intro z
      change orth.map p 0 (X.val.level 0).point = b (r z.val)
      rw [(rb _).mpr z.property,b.point_eq]
      exact (orth.map p 0).point_eq)
  have mb (z : Disk 1) (h : r z = circleObj.val.point) :
      m z = (X.val.level 0).point := DFunLike.congr_fun hm ⟨z,(rb z).mp h⟩
  choose s hs using hr.surjective
  have ms (z : Disk 1) : m (s (r z)) = m z := by
    rcases hf _ _ (e.injective (hs (r z))) with h|h
    · exact congrArg m h
    · have ht : r (s (r z)) = circleObj.val.point := congrArg e h
      exact (mb _ ht).trans (mb _ ((hs _).symm.trans ht)).symm
  refine ⟨⟨⟨m ∘ s,hr.continuous_iff.mpr (m.continuous.congr fun z => (ms z).symm)⟩,
    mb _ (hs _)⟩,?_⟩
  apply BasedMap.ext
  intro x
  exact (DFunLike.congr_fun hm' (s x)).trans (congrArg b.hom (hs x))

lemma circleCof (p : Presentation.{u}) : letI := p.model; IsCofibrant K.{u} := by
  let := p.model
  rw [isCofibrant_iff,cofibration_iff,p.cof_eq]
  intro X Y f hf
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨l,hl⟩ := circleLift hf (Enriched.freeEquiv (show Map K Y from b))
  let m : K ⟶ X := Enriched.freeEquiv.symm l
  refine ⟨⟨m,initialIsInitial.hom_ext _ _,?_⟩⟩
  apply Enriched.freeEquiv.injective
  exact (congrArg ((orth.map f 0).comp) (Enriched.freeEquiv.apply_symm_apply l)).trans hl

lemma levelIso {A B : ConvenientSpectrum.{u}} (f : A ⟶ B)
    (e : ∀ n, A.obj.stage n ≃ₜ B.obj.stage n) (he : ∀ n x, f.hom.level n x = e n x) :
    IsIso f := by
  have h (n) : (e n).symm (B.obj.stage n).point = (A.obj.stage n).point :=
    (e n).symm_apply_eq.mpr ((f.hom.level n).point_eq.symm.trans (he n _))
  let g : B ⟶ A := ⟨{
    level n := ⟨⟨(e n).symm,(e n).symm.continuous⟩,h n⟩
    commute := by
      intro n t x
      apply (e (n+1)).injective
      change e _ ((e _).symm _) = e _ (A.obj.structureMap n (suspMk _ t ((e n).symm x)))
      rw [Homeomorph.apply_symm_apply,← he,f.hom.commute,he,Homeomorph.apply_symm_apply] }⟩
  refine ⟨⟨g,ObjectProperty.hom_ext _ (SpectrumMap.ext ?_),ObjectProperty.hom_ext _ (SpectrumMap.ext ?_)⟩⟩
  · intro n x
    exact (congrArg (e n).symm (he n x)).trans ((e n).symm_apply_apply _)
  · intro n x
    exact (he n ((e n).symm x)).trans ((e n).apply_symm_apply _)

abbrev R := OrthogonalSpec.restriction.{u}

lemma tensorSusp (p : Presentation.{u}) : letI := p.strict
    Nonempty ((R ⋙ suspensionFunctor) ≅ (tensorRight K ⋙ R)) := by
  let := p.strict
  obtain ⟨q,_,_,_,h⟩ := suspensionCircleTensors.{u}
  have levels (A : Sp.{u}) :
      ∃ e : ∀ n, suspension (A.val.level n) ≃ₜ (A ⊗ K).val.level n,
        ∀ n t x, e n (suspMk _ t x) = (p.d A K).p n 0 x (EnrichedSpec.gen 0 circleObj (q t)) := by
    obtain ⟨_,w⟩ := Convolution.tensor A circleObj
    obtain ⟨b,hb⟩ := w (A ⊗ K) (p.d A K)
    choose l r hl hr hm using fun n => h _ (A.property.convenient n)
    refine ⟨fun n => (r n).trans (b n), fun n t x => ?_⟩
    exact (congrArg (b n) (hm n t x).2).trans (hb n x _)
  choose e he using levels
  have base (A : Sp.{u}) (n) : e A n (suspension (A.val.level n)).point =
      ((A ⊗ K).val.level n).point := by
    rw [← Cofiber.susZero _ (A.val.level n).point,he]
    exact (Convolution.pairing (p.d A K)).left _ _ _
  let m (A : Sp.{u}) : (R ⋙ suspensionFunctor).obj A ⟶ (tensorRight K ⋙ R).obj A := ⟨{
    level n := ⟨⟨e A n,(e A n).continuous⟩,base A n⟩
    commute := by
      intro n t z
      induction z using Cofiber.susInd (A.val.level n) with
      | h s x =>
        let j := OrthogonalSpec.circle n t
        change e A (n+1) (suspMk _ s (A.val.act j x)) =
          (A ⊗ K).val.act j (e A n (suspMk _ s x))
        rw [he,he]
        have w := (Convolution.pairing (p.d A K)).nat j (unit 0) x
          (EnrichedSpec.gen 0 circleObj (q s))
        rw [K.property.identity,Convolution.dsZero] at w
        exact w }⟩
  have mi (A : Sp.{u}) : IsIso (m A) := levelIso (m A) (e A) (fun _ _ => rfl)
  refine ⟨NatIso.ofComponents (fun A => asIso (m A)) ?_⟩
  intro A B f
  apply ObjectProperty.hom_ext
  apply SpectrumMap.ext
  intro n z
  induction z using Cofiber.susInd (A.val.level n) with
  | h t x =>
    change e B n (suspMk _ t ((show Map A B from f).level n x)) =
      (show Map (A ⊗ K) (B ⊗ K) from f ▷ K).level n (e A n (suspMk _ t x))
    rw [he,he]
    have w := p.maps f (𝟙 K) n 0 x (EnrichedSpec.gen 0 circleObj (q t))
    rw [tensorHom_id] at w
    exact w.symm

abbrev shiftF := stableShiftEquivalence.{u}.functor

def shiftIso : suspensionFunctor ⋙ L.{u} ≅ L ⋙ shiftF :=
  SuspensionStableComparison.suspensionLocalizationIso.some ≪≫
    stableShiftEquivalence_forward.some

def piShift (j : ℤ) : P.{u} j ≅ shiftF ⋙ P (j+1) := by
  let h := JointGeometry.StableExact.homotopyCofiberExact.{u}.choose
  let d := h.choose
  let t : stableGroupFunctor j ≅ suspensionFunctor ⋙ stableGroupFunctor (j+1) :=
    NatIso.ofComponents (fun E => d E.obj j) (fun f => h.choose_spec.1 f.hom j)
  letI : L.{u}.IsLocalization convenientStableEquivalence :=
    inferInstanceAs (convenientStableEquivalence.Q.IsLocalization convenientStableEquivalence)
  exact Localization.liftNatIso L convenientStableEquivalence (L ⋙ P j)
    (L ⋙ shiftF ⋙ P (j+1)) _ _
    (Triangles.πfac j ≪≫ t ≪≫ Functor.isoWhiskerLeft suspensionFunctor
      (Triangles.πfac (j+1)).symm ≪≫ Functor.isoWhiskerRight shiftIso (P (j+1)))

open CategoryTheory.Functor (isoWhiskerLeft isoWhiskerRight)

def derivedSusp (p : Presentation.{u}) : letI := p.derived
    p.comparison.inverse ⋙ shiftF ≅ tensorRight (orthQ.obj K) ⋙ p.comparison.inverse := by
  letI := p.model
  letI := p.strict
  letI := p.closedCof
  letI := p.derived
  letI := p.descent
  have loc : orthQ.{u}.IsLocalization (weakEquivalences Sp) := by
    rw [p.weak_eq]
    infer_instance
  let Q := CofibrantObject.ι ⋙ orthQ.{u}
  let W := weakEquivalences (CofibrantObject Sp.{u})
  let k : CofibrantObject Sp.{u} := ⟨K,circleCof p⟩
  let im : Q ⋙ tensorRight (orthQ.obj K) ≅
      CofibrantObject.ι ⋙ tensorRight K ⋙ orthQ :=
    NatIso.ofComponents (fun X => Functor.Monoidal.μIso Q X k)
      (fun f => Functor.LaxMonoidal.μ_natural_left Q f k)
  let a : orthQ ⋙ p.comparison.inverse ≅ R ⋙ L := p.restricts.some
  let b : orthQ ⋙ p.comparison.inverse ⋙ shiftF ≅ tensorRight K ⋙ orthQ ⋙ p.comparison.inverse :=
    isoWhiskerRight a shiftF ≪≫ isoWhiskerLeft R shiftIso.symm ≪≫
      isoWhiskerRight (tensorSusp p).some L ≪≫ isoWhiskerLeft (tensorRight K) a.symm
  exact Localization.liftNatIso Q W (Q ⋙ p.comparison.inverse ⋙ shiftF)
    (Q ⋙ tensorRight (orthQ.obj K) ⋙ p.comparison.inverse) _ _
    (isoWhiskerLeft CofibrantObject.ι b ≪≫ isoWhiskerRight im.symm p.comparison.inverse)

def frontShift (p : Presentation.{u}) : letI := p.derived
    p.comparison.functor ⋙ tensorRight (orthQ.obj K) ≅ shiftF ⋙ p.comparison.functor := by
  letI := p.derived
  let e := p.comparison
  let T := tensorRight (orthQ.obj K)
  let a : e.functor ⋙ T ⋙ e.inverse ≅ shiftF :=
    isoWhiskerLeft e.functor (derivedSusp p).symm ≪≫ isoWhiskerRight e.unitIso.symm shiftF
  exact isoWhiskerLeft (e.functor ⋙ T) e.counitIso.symm ≪≫ isoWhiskerRight a e.functor

def smashShift (p : Presentation.{u}) (E : ConvenientSpectrum.{u}) :
    smashF p E ⋙ shiftF ≅ shiftF ⋙ smashF p E := by
  letI := p.derived
  let e := p.comparison
  let Z := e.functor.obj (L.obj E)
  let B := orthQ.obj K.{u}
  let a : tensorLeft Z ⋙ tensorRight B ≅ tensorRight B ⋙ tensorLeft Z :=
    NatIso.ofComponents (fun Y => α_ Z Y B) (fun f => associator_naturality_middle Z f B)
  exact isoWhiskerLeft (e.functor ⋙ tensorLeft Z) (derivedSusp p) ≪≫
    isoWhiskerLeft e.functor (isoWhiskerRight a e.inverse) ≪≫
    isoWhiskerRight (frontShift p) (tensorLeft Z ⋙ e.inverse)

def smashSuspension (p : Presentation.{u}) (E : ConvenientSpectrum.{u}) :
    SuspensionLaw (smashF p E) := fun j =>
  isoWhiskerLeft (L ⋙ smashF p E) (piShift j) ≪≫
    isoWhiskerLeft L (isoWhiskerRight (smashShift p E) (P (j+1))) ≪≫
    isoWhiskerRight shiftIso.symm (G (smashF p E) (j+1))

theorem homological : ExactSpec.homological.{u} := by
  refine ⟨Theories.hasPresentation,?_⟩
  intro p E
  let := p.derived
  let := smashAdj p E
  let T := homTheory (smashF p E) (smashSuspension p E)
  let F := p.comparison.functor ⋙ tensorLeft (p.comparison.functor.obj (L.obj E))
  refine ⟨T,fun j X => ((comparePi p j).app (F.obj (L.obj (free X)))).addCommGroupIsoToAddEquiv,?_⟩
  intro j X Y f a
  exact ConcreteCategory.congr_hom ((comparePi p j).hom.naturality (F.map (induced f))) a

end IndexGeometry.TOP05.Exactness
