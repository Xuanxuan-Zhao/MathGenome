import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomCochains
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Mathlib.Algebra.Category.ModuleCat.Products
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AdvancedHomologicalAlgebra.SheafTheory
open AdvancedHomologicalAlgebra.SheafInjectivesAndRestriction
open CochainComplex.HomComplex
open Specs.SchemeFoundations.DerivedSheafHomCochains

universe u

namespace SchemeFoundations.DerivedSheafHom.Cochains

open LineBundleSpecs
open private mapHomOn homPresheafMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private homOn_ext from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

theorem restrictionPreservesInjectives : restrictionPreservesInjectivesType.{u} :=
  fun _ U I hI => DerivedSchemeSections.openRestrictionInjective U I hI

theorem extensionByZeroExact : extensionByZeroExactType.{u} := by
  intro X U
  let L := extensionByZero X.ringCatSheaf U
  have e : restriction X.ringCatSheaf U ≅ onOpen U := Scheme.Modules.overFunctorEquiv U
  have h := Expected.extension_exact X.ringCatSheaf U
  exact ⟨L, ⟨(extensionAdjunction X.ringCatSheaf U).ofNatIsoRight e⟩, h.1, h.2⟩

variable {X : Scheme.{u}}

def homMap {A A' B B' : X.Modules} (a : A' ⟶ A) (b : B ⟶ B') :
    internalHom A B ⟶ internalHom A' B' :=
  (sheafification X).map (homPresheafMap a b)

theorem homMap_app {A A' B B' : X.Modules} (a : A' ⟶ A) (b : B ⟶ B')
    (U : X.Opens) (v : HomOn A B U) :
    (homMap a b).app U ((homToSheaf A B).app (op U) v) =
      (homToSheaf A' B').app (op U) (mapHomOn a b v) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  have h : homToSheaf A B ≫ (homMap a b).val =
      homPresheafMap a b ≫ homToSheaf A' B' := by
    have hr := adj.homEquiv_naturality_right (𝟙 (internalHom A B)) (homMap a b)
    have hl := adj.homEquiv_naturality_left (homPresheafMap a b) (𝟙 (internalHom A' B'))
    let e := adj.homEquiv (homPresheaf A B) (internalHom A' B')
    have hi := congrArg e (Category.id_comp (homMap a b))
    have hj := congrArg e (Category.comp_id (homMap a b))
    exact hr.symm.trans (hi.trans (hj.symm.trans hl))
  exact congr($(h).app (op U) v)

def internalHomMaps : InternalMaps.{u} where
  map := homMap
  app a b U v := ⟨mapHomOn a b v, homMap_app a b U v, fun _ _ => rfl⟩

theorem internalMaps : internalMapsType.{u} := ⟨internalHomMaps⟩

/-- View a local linear morphism as a map of modules over the opens site of
the specified open. -/
def localMapEquiv (A B : X.Modules) (U : X.Opens) :
    HomOn A B U ≃ (A.over U ⟶ B.over U) where
  toFun a := ⟨PresheafOfModules.homMk a.val (fun V r m => a.map_smul V.unop r m)⟩
  invFun f := ⟨(PresheafOfModules.toPresheaf (X.ringCatSheaf.over U).obj).map f.val,
    fun V r m => (f.val.app (op V)).hom.map_smul r m⟩
  left_inv _ := rfl
  right_inv f := by
    ext V m
    rfl

private theorem zeroExtendCounitMono (U : X.Opens) (A : X.PresheafOfModules) :
    Mono (zeroExtendCounit X.ringCatSheaf U A) := by
  classical
  apply PresheafOfModules.mono_of_injective
  intro W x y h
  funext hx
  change (if hW : W.unop ≤ U then x ⟨hW⟩ else (0 : A.obj W)) =
    (if hW : W.unop ≤ U then y ⟨hW⟩ else (0 : A.obj W)) at h
  simpa only [hx.down, ↓reduceDIte] using h

private theorem extensionCounitMono (U : X.Opens) (A : X.Modules) :
    Mono ((explicitExtensionAdjunction X.ringCatSheaf U).counit.app A) := by
  let F := sheafification X
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let f := zeroExtendCounit X.ringCatSheaf U A.val
  letI : Mono f := zeroExtendCounitMono U A.val
  have h : (explicitExtensionAdjunction X.ringCatSheaf U).counit.app A =
      F.map f ≫ adj.counit.app A := by
    rw [← Adjunction.homEquiv_symm_id, explicitExtensionAdjunction,
      Adjunction.mkOfHomEquiv_homEquiv]
    change (adj.homEquiv _ A).symm
      (((zeroExtendAdjunction X.ringCatSheaf U).homEquiv _ A.val).symm (𝟙 _)) =
      F.map f ≫ adj.counit.app A
    rw [Adjunction.homEquiv_symm_id, Adjunction.homEquiv_counit]
    rfl
  rw [h]
  have hF : (sheafification X).PreservesMonomorphisms := inferInstanceAs
    ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).PreservesMonomorphisms)
  have h₁ : Mono (F.map f) := hF.preserves f
  have h₂ : IsIso (adj.counit.app A) := inferInstance
  exact mono_comp (F.map f) (adj.counit.app A)

/-- A local map into an injective module extends to the whole scheme. -/
theorem extendLocalMap (A I : X.Modules) [Injective I] (V : X.Opens)
    (f : A.over V ⟶ I.over V) :
    ∃ g : A ⟶ I, (SheafOfModules.overFunctor X.ringCatSheaf V).map g = f := by
  let adj := explicitExtensionAdjunction X.ringCatSheaf V
  letI : Mono (adj.counit.app A) := extensionCounitMono V A
  let f' := (adj.homEquiv (A.over V) I).symm f
  obtain ⟨g, hg⟩ := Injective.factors (J := I) f' (adj.counit.app A)
  refine ⟨g, (adj.homEquiv (A.over V) I).symm.injective ?_⟩
  calc
    (adj.homEquiv (A.over V) I).symm
        ((SheafOfModules.overFunctor X.ringCatSheaf V).map g) =
          adj.counit.app A ≫ g := by
      have h := adj.homEquiv_naturality_right_symm
        (𝟙 (A.over V)) g
      rw [Category.id_comp, adj.homEquiv_symm_id] at h
      exact h
    _ = _ := hg

theorem flasqueHom : flasqueHomType.{u} := by
  intro X A I hI V W hVW x
  letI := hI
  haveI : IsIso (homToSheaf A I) := LineBundles.homSections X A I
  let e := asIso (homToSheaf A I)
  let f : HomOn A I V := e.inv.app (op V) x
  obtain ⟨g, hg⟩ := extendLocalMap A I V (localMapEquiv A I V f)
  let gW := (localMapEquiv A I W).symm (g.over W)
  refine ⟨(homToSheaf A I).app (op W) gW, ?_⟩
  have hn := PresheafOfModules.naturality_apply (homToSheaf A I) (homOfLE hVW).op gW
  change (homToSheaf A I).app (op V) (HomOn.restrict (homOfLE hVW) gW) =
    _ at hn
  rw [← hn]
  have he : HomOn.restrict (homOfLE hVW) gW = f := by
    rw [← (localMapEquiv A I V).symm_apply_apply f, ← hg]
    rfl
  rw [he]
  exact congrArg (fun k : (internalHom A I).val ⟶ (internalHom A I).val => k.app (op V) x)
    e.inv_hom_id


section SignedComplex

open CategoryTheory.Preadditive
open SchemeFoundations.DerivedSchemeSections (sections)

private theorem presheafMap_id (A B : X.Modules) :
    homPresheafMap (𝟙 A) (𝟙 B) = 𝟙 (homPresheaf A B) := by
  ext U v
  apply homOn_ext
  intro V x
  rfl

private theorem presheafMap_comp {A A' A'' B B' B'' : X.Modules}
    (a : A' ⟶ A) (a' : A'' ⟶ A') (b : B ⟶ B') (b' : B' ⟶ B'') :
    homPresheafMap a b ≫ homPresheafMap a' b' = homPresheafMap (a' ≫ a) (b ≫ b') := by
  ext U v
  apply homOn_ext
  intro V x
  rfl

private theorem presheafMap_zero_left {A A' B B' : X.Modules} (b : B ⟶ B') :
    homPresheafMap (0 : A' ⟶ A) b = 0 := by
  ext U v
  apply homOn_ext
  intro V x
  change b.app V.left (v.val.app (op V) ((0 : A' ⟶ A).app V.left x)) = 0
  change b.app V.left (v.val.app (op V) (0 : Γ(A, V.left))) = 0
  rw [(ConcreteCategory.hom ((v.val).app (op V))).map_zero,
    (ConcreteCategory.hom (b.app V.left)).map_zero]

private theorem presheafMap_zero_right {A A' B B' : X.Modules} (a : A' ⟶ A) :
    homPresheafMap a (0 : B ⟶ B') = 0 := by
  ext U v
  apply homOn_ext
  intros
  rfl

@[simp] theorem homMap_id (A B : X.Modules) :
    homMap (𝟙 A) (𝟙 B) = 𝟙 (internalHom A B) := by
  rw [homMap, presheafMap_id]
  exact (sheafification X).map_id _

@[reassoc] theorem homMap_comp {A A' A'' B B' B'' : X.Modules}
    (a : A' ⟶ A) (a' : A'' ⟶ A') (b : B ⟶ B') (b' : B' ⟶ B'') :
    homMap a b ≫ homMap a' b' = homMap (a' ≫ a) (b ≫ b') := by
  rw [homMap, homMap, homMap, ← Functor.map_comp, presheafMap_comp]

private instance sheafificationAdditive : (sheafification X).Additive := by
  let F := sheafification X
  have hF : PreservesFiniteLimits F := inferInstanceAs
    (PreservesFiniteLimits (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)))
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts F
  exact Functor.additive_of_preservesBinaryBiproducts F

@[simp] theorem homMap_zero_left {A A' B B' : X.Modules} (b : B ⟶ B') :
    homMap (0 : A' ⟶ A) b = 0 := by
  rw [homMap, presheafMap_zero_left]
  exact Functor.map_zero (sheafification X) _ _

@[simp] theorem homMap_zero_right {A A' B B' : X.Modules} (a : A' ⟶ A) :
    homMap a (0 : B ⟶ B') = 0 := by
  rw [homMap, presheafMap_zero_right]
  exact Functor.map_zero (sheafification X) _ _

abbrev homFactors (A B : Complex X) (r : ℤ) (t : Triplet r) :=
  internalHom (A.X t.p) (B.X t.q)

abbrev homTerm (A B : Complex X) (r : ℤ) := ∏ᶜ (homFactors A B r)

private def homDifferential (A B : Complex X) (r s : ℤ) : homTerm A B r ⟶ homTerm A B s :=
  if h : r + 1 = s then
    Pi.lift fun t =>
      (Pi.π (homFactors A B r) ⟨t.p, t.p + r, rfl⟩ ≫
        homMap (𝟙 _) (B.d (t.p + r) t.q)) +
      s.negOnePow • (Pi.π (homFactors A B r) ⟨t.p + 1, t.q, by have := t.hpq; omega⟩ ≫
        homMap (A.d t.p (t.p + 1)) (𝟙 _))
  else 0

@[reassoc] lemma homDifferential_π (A B : Complex X) (r s : ℤ) (h : r + 1 = s)
    (p q : ℤ) (hpq : p + s = q) :
    homDifferential A B r s ≫ Pi.π (homFactors A B s) ⟨p, q, hpq⟩ =
      (Pi.π (homFactors A B r) ⟨p, p + r, rfl⟩ ≫ homMap (𝟙 _) (B.d (p + r) q)) +
      s.negOnePow • (Pi.π (homFactors A B r) ⟨p + 1, q, by omega⟩ ≫
        homMap (A.d p (p + 1)) (𝟙 _)) := by
  simp only [homDifferential, dite_eq_left h, Pi.lift_comp_π]

@[reassoc] lemma homDifferential_component (A B : Complex X) (r s : ℤ)
    (h : r + 1 = s) (p q q₀ : ℤ) (hpq : p + s = q) (hq₀ : p + r = q₀) :
    homDifferential A B r s ≫ Pi.π (homFactors A B s) ⟨p, q, hpq⟩ =
      (Pi.π (homFactors A B r) ⟨p, q₀, hq₀⟩ ≫ homMap (𝟙 _) (B.d q₀ q)) +
      s.negOnePow • (Pi.π (homFactors A B r) ⟨p + 1, q, by omega⟩ ≫
        homMap (A.d p (p + 1)) (𝟙 _)) := by
  subst q₀
  exact homDifferential_π A B r s h p q hpq

private lemma homDifferential_squared (A B : Complex X) (r : ℤ) :
    homDifferential A B r (r + 1) ≫ homDifferential A B (r + 1) (r + 1 + 1) = 0 := by
  apply Pi.hom_ext
  rintro ⟨p, q, hq⟩
  simp only [Category.assoc, zero_comp, homDifferential_π A B (r + 1) _ rfl,
    comp_add, Linear.comp_units_smul]
  rw [homDifferential_π_assoc A B r (r + 1) rfl p (p + (r + 1)) rfl,
    homDifferential_component_assoc A B r (r + 1) rfl (p + 1) q (p + (r + 1))
      (by omega) (by omega)]
  simp only [add_comp, Linear.units_smul_comp, Category.assoc, homMap_comp,
    Category.id_comp, Category.comp_id, HomologicalComplex.d_comp_d,
    homMap_zero_left, homMap_zero_right, comp_zero, smul_zero, zero_add, add_zero]
  rw [Int.negOnePow_succ (r + 1)]
  simp

/-- The signed product total complex. In each degree only finitely many
factors are nonzero when the source is bounded. -/
def signedHomComplex (A B : Complex X) : Complex X where
  X := homTerm A B
  d := homDifferential A B
  shape r s h := dite_eq_right (fun e => h (by simpa [ComplexShape.up] using e))
  d_comp_d' r s t hrs hst := by
    obtain rfl : r + 1 = s := by simpa [ComplexShape.up] using hrs
    obtain rfl : r + 1 + 1 = t := by simpa [ComplexShape.up] using hst
    exact homDifferential_squared A B r

private def homTermMap {A A' B B' : Complex X} (f : A' ⟶ A) (g : B ⟶ B') (r : ℤ) :
    homTerm A B r ⟶ homTerm A' B' r :=
  Pi.lift fun t => Pi.π (homFactors A B r) t ≫ homMap (f.f t.p) (g.f t.q)

@[reassoc] lemma homTermMap_π {A A' B B' : Complex X}
    (f : A' ⟶ A) (g : B ⟶ B') (r : ℤ) (t : Triplet r) :
    homTermMap f g r ≫ Pi.π (homFactors A' B' r) t =
      Pi.π (homFactors A B r) t ≫ homMap (f.f t.p) (g.f t.q) := Pi.lift_comp_π _ _

def signedHomMap {A A' B B' : Complex X} (f : A' ⟶ A) (g : B ⟶ B') :
    signedHomComplex A B ⟶ signedHomComplex A' B' where
  f := homTermMap f g
  comm' r s hrs := by
    have h : r + 1 = s := by simpa [ComplexShape.up] using hrs
    apply Pi.hom_ext
    rintro ⟨p, q, hpq⟩
    change (homTermMap f g r ≫ homDifferential A' B' r s) ≫
          Pi.π (homFactors A' B' s) ⟨p, q, hpq⟩ =
        (homDifferential A B r s ≫ homTermMap f g s) ≫
          Pi.π (homFactors A' B' s) ⟨p, q, hpq⟩
    simp only [Category.assoc, homDifferential_π A' B' _ _ h, comp_add, Linear.comp_units_smul,
      homTermMap_π_assoc, homTermMap_π, homDifferential_π_assoc A B _ _ h,
      add_comp, Linear.units_smul_comp, homMap_comp, Category.id_comp, Category.comp_id]
    rw [← f.comm, g.comm]

def signedHomFunctor (X : Scheme.{u}) : (Complex X)ᵒᵖ × Complex X ⥤ Complex X where
  obj K := signedHomComplex K.1.unop K.2
  map f := signedHomMap f.1.unop f.2
  map_id K := by
    apply HomologicalComplex.hom_ext
    intro r
    apply Pi.hom_ext
    intro t
    change homTermMap (𝟙 _) (𝟙 _) r ≫ Pi.π _ t = 𝟙 _ ≫ Pi.π _ t
    simp [homTermMap_π]
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro r
    apply Pi.hom_ext
    intro t
    change homTermMap (g.1.unop ≫ f.1.unop) (f.2 ≫ g.2) r ≫ Pi.π _ t =
      (homTermMap f.1.unop f.2 r ≫ homTermMap g.1.unop g.2 r) ≫ Pi.π _ t
    simp [homTermMap_π, homTermMap_π_assoc, homMap_comp, Category.assoc]

lemma signedHomBoundedBelow (A : BoundedComplex X) (B : CochainComplex.Plus X.Modules) :
    CochainComplex.plus X.Modules (signedHomComplex A.obj B.obj) := by
  obtain ⟨h, hh⟩ := A.property.2
  obtain ⟨l, hl⟩ := B.property
  refine ⟨l - h, (CochainComplex.isStrictlyGE_iff _ _).2 ?_⟩
  intro r hr
  rw [IsZero.iff_id_eq_zero]
  apply Pi.hom_ext
  intro t
  simp only [Category.id_comp, zero_comp]
  by_cases ht : h < t.p
  · have hz := A.obj.isZero_of_isStrictlyLE h t.p ht
    have he : 𝟙 (internalHom (A.obj.X t.p) (B.obj.X t.q)) = 0 := by
      rw [← homMap_id, hz.eq_of_src (𝟙 _) 0, homMap_zero_left]
    rw [← Category.comp_id (Pi.π _ t), he, comp_zero]
  · have hz := B.obj.isZero_of_isStrictlyGE l t.q (by have := t.hpq; omega)
    have he : 𝟙 (internalHom (A.obj.X t.p) (B.obj.X t.q)) = 0 := by
      rw [← homMap_id, hz.eq_of_src (𝟙 _) 0, homMap_zero_right]
    rw [← Category.comp_id (Pi.π _ t), he, comp_zero]

/-- Sections of each sheaf-valued Hom term, with the projections given
by evaluation of the product projections. -/
def homTermSections (U : X.Opens) (A B : Complex X) (r : ℤ) :
    (DerivedSchemeSections.sections U).obj (homTerm A B r) ≅
      ModuleCat.of Γ(X, U) (∀ t : Triplet r,
        (DerivedSchemeSections.sections U).obj (homFactors A B r t)) :=
  let F := SheafOfModules.evaluation X.ringCatSheaf (op U)
  PreservesProduct.iso F (homFactors A B r) ≪≫
    ModuleCat.piIsoPi (fun t => F.obj (homFactors A B r t))

lemma homTermSections_apply (U : X.Opens) (A B : Complex X) (r : ℤ)
    (x : (sections U).obj (homTerm A B r)) (t : Triplet r) :
    (homTermSections U A B r).hom x t = (Pi.π (homFactors A B r) t).app U x := by
  let F := SheafOfModules.evaluation X.ringCatSheaf (op U)
  change ((PreservesProduct.iso F _).hom ≫ (ModuleCat.piIsoPi _).hom) x t =
    (F.map (Pi.π _ t)) x
  have h := calc
    (PreservesProduct.iso F (homFactors A B r)).hom ≫
        (ModuleCat.piIsoPi _).hom ≫ ModuleCat.ofHom (LinearMap.proj t) =
      (PreservesProduct.iso F _).hom ≫ Pi.π _ t := by rw [ModuleCat.piIsoPi_hom_ker_subtype]
    _ = F.map (Pi.π _ t) := piComparison_comp_π _ _ _
  exact congr($h x)

/-- Each term of the signed Hom into a termwise injective complex is flasque. -/
theorem signedHomTermsFlasque (A I : Complex X) (hI : ∀ q, Injective (I.X q)) (r : ℤ) :
    IsFlasque X.ringCatSheaf ((signedHomComplex A I).X r) := by
  classical
  intro V W h x
  let i := homOfLE h
  let f := homFactors A I r
  let π := Pi.π f
  let eV := homTermSections V A I r
  let eW := homTermSections W A I r
  have hs (t : Triplet r) := flasqueHom X (A.X t.p) (I.X t.q) (hI _) V W h
  choose y hy using fun t => hs t (eV.hom x t)
  refine ⟨eW.inv y, eV.toLinearEquiv.injective ?_⟩
  funext t
  have hW : (π t).app W (eW.inv y) = y t := by
    rw [← homTermSections_apply W A I r (eW.inv y) t]
    exact congrArg (fun z : ∀ t, (sections W).obj (f t) => z t)
      (eW.toLinearEquiv.apply_symm_apply y)
  have hn := PresheafOfModules.naturality_apply (π t).val i.op (eW.inv y)
  change eV.hom (((signedHomComplex A I).X r).val.map i.op (eW.inv y)) t = eV.hom x t
  rw [homTermSections_apply V A I r]
  exact hn.trans ((congrArg (fun x => (f t).val.map i.op x) hW).trans (hy t))

/-- Sections of internal Hom over an open are the morphisms of the two
restricted modules on the over site. -/
def homSectionEquiv (A B : X.Modules) (U : X.Opens) :
    Γ(internalHom A B, U) ≃+ (A.over U ⟶ B.over U) := by
  letI : IsIso (homToSheaf A B) := LineBundles.homSections X A B
  let e := (PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)).mapIso
    (asIso (homToSheaf A B))
  exact e.symm.toLinearEquiv.toAddEquiv.trans
    { toEquiv := localMapEquiv A B U
      map_add' := fun _ _ => rfl }

end SignedComplex


section LocalSections

open CategoryTheory.Preadditive
open SchemeFoundations.DerivedSchemeSections (sections)

private def homOnOpen (U : X.Opens) (A B : X.Modules) :
    (A.over U ⟶ B.over U) ≃+ ((onOpen U).obj A ⟶ (onOpen U).obj B) := by
  let E := Scheme.Modules.overEquiv U
  let e := Scheme.Modules.overFunctorEquiv U
  letI : E.functor.Additive := Functor.additive_of_preserves_binary_products E.functor
  exact (AddEquiv.ofBijective E.functor.mapAddHom (E.fullyFaithfulFunctor.map_bijective _ _)).trans
    (Linear.homCongr ℤ (e.app A) (e.app B)).toAddEquiv

private lemma homOnOpen_comp (U : X.Opens) {A A' B B' : X.Modules}
    (f : A' ⟶ A) (g : B ⟶ B') (a : A.over U ⟶ B.over U) :
    homOnOpen U A' B' (f.over U ≫ a ≫ g.over U) =
      (onOpen U).map f ≫ homOnOpen U A B a ≫ (onOpen U).map g := by
  let e := Scheme.Modules.overFunctorEquiv U
  let F := (Scheme.Modules.overEquiv U).functor
  change (e.inv.app A') ≫ F.map (f.over U ≫ a ≫ g.over U) ≫ e.hom.app B' =
    (onOpen U).map f ≫ (e.inv.app A ≫ F.map a ≫ e.hom.app B) ≫ (onOpen U).map g
  simp only [Functor.map_comp, Category.assoc]
  erw [← e.inv.naturality_assoc f, e.hom.naturality g]

def homSectionOnOpen (A B : X.Modules) (U : X.Opens) :
    Γ(internalHom A B, U) ≃+ ((onOpen U).obj A ⟶ (onOpen U).obj B) :=
  (homSectionEquiv A B U).trans (homOnOpen U A B)

lemma homSectionOnOpen_map (U : X.Opens) {A A' B B' : X.Modules}
    (f : A' ⟶ A) (g : B ⟶ B') (a : Γ(internalHom A B, U)) :
    homSectionOnOpen A' B' U ((homMap f g).app U a) =
      (onOpen U).map f ≫ homSectionOnOpen A B U a ≫ (onOpen U).map g := by
  haveI : IsIso (homToSheaf A B) := LineBundles.homSections X A B
  let E := PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)
  let e := E.mapIso (asIso (homToSheaf A B))
  obtain ⟨v, rfl⟩ : ∃ v : HomOn A B U, (homToSheaf A B).app (op U) v = a :=
    e.toLinearEquiv.surjective a
  rw [homMap_app]
  have he (C D : X.Modules) (z : HomOn C D U) :
      homSectionOnOpen C D U ((homToSheaf C D).app (op U) z) =
        homOnOpen U C D (localMapEquiv C D U z) := by
    letI : IsIso (homToSheaf C D) := LineBundles.homSections X C D
    let e := E.mapIso (asIso (homToSheaf C D))
    exact congrArg (fun z : HomOn C D U => homOnOpen U C D (localMapEquiv C D U z))
      (e.toLinearEquiv.symm_apply_apply z)
  rw [he, he, ← homOnOpen_comp]
  rfl

private def homCochainSections (U : X.Opens) (A B : Complex X) (r : ℤ) :
    Γ(homTerm A B r, U) ≃+
      Cochain ((onOpenComplex U).obj A) ((onOpenComplex U).obj B) r :=
  (homTermSections U A B r).toLinearEquiv.toAddEquiv.trans <|
    AddEquiv.piCongrRight (fun t => homSectionOnOpen (A.X t.p) (B.X t.q) U)

lemma homCochainSections_v (U : X.Opens) (A B : Complex X) (r : ℤ)
    (x : Γ(homTerm A B r, U)) (p q : ℤ) (hpq : p + r = q) :
    (homCochainSections U A B r x).v p q hpq =
      homSectionOnOpen (A.X p) (B.X q) U ((Pi.π (homFactors A B r) ⟨p, q, hpq⟩).app U x) := by
  exact congrArg (homSectionOnOpen (A.X p) (B.X q) U)
    (homTermSections_apply U A B r x ⟨p, q, hpq⟩)

private lemma app_add_apply {A B : X.Modules} (U : X.Opens)
    (f g : A ⟶ B) (x : Γ(A, U)) :
    (f + g).app U x = f.app U x + g.app U x := rfl

private lemma app_comp_apply {A B C : X.Modules} (U : X.Opens)
    (f : A ⟶ B) (g : B ⟶ C) (x : Γ(A, U)) :
    (f ≫ g).app U x = g.app U (f.app U x) := rfl

private lemma app_signed_apply {A B : X.Modules} (U : X.Opens)
    (n : ℤˣ) (f : A ⟶ B) (x : Γ(A, U)) :
    (n • f).app U x = n • f.app U x := by
  let F := sections U ⋙ forget₂ (ModuleCat.{u} Γ(X, U)) AddCommGrpCat.{u}
  exact congr($(F.map_units_smul n f) x)

/-- The ordinary signed Hom complex on the actual open computes the
underlying abelian-group complex of sections, with the same signs. -/
def signedHomSectionsIso (U : X.Opens) (A B : Complex X) :
    (underlyingSections U).obj (signedHomComplex A B) ≅
      CochainComplex.HomComplex ((onOpenComplex U).obj A) ((onOpenComplex U).obj B) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun r => (homCochainSections U A B r).toAddCommGrpIso) ?_
  intro r s hrs
  have h : r + 1 = s := by simpa [ComplexShape.up] using hrs
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change δ r s (homCochainSections U A B r x) =
    homCochainSections U A B s ((homDifferential A B r s).app U x)
  apply Cochain.ext
  intro p q hpq
  rw [δ_v _ _ h _ _ _ hpq (p + r) (p + 1) (by omega) rfl]
  rw [homCochainSections_v, homCochainSections_v, homCochainSections_v]
  have hd := congr($(homDifferential_π A B r s h p q hpq).app U x)
  change (Pi.π (homFactors A B s) ⟨p, q, hpq⟩).app U
      ((homDifferential A B r s).app U x) = _ at hd
  rw [hd]
  have hsign (n : ℤˣ) (a : Γ(internalHom (A.X p) (B.X q), U)) :
      homSectionOnOpen (A.X p) (B.X q) U (n • a) =
        n • homSectionOnOpen (A.X p) (B.X q) U a :=
    map_zsmul (homSectionOnOpen (A.X p) (B.X q) U) (n : ℤ) a
  have hid (M : X.Modules) : (onOpen U).map (𝟙 M) = 𝟙 ((onOpen U).obj M) :=
    (onOpen U).map_id M
  simp only [app_add_apply, app_comp_apply, app_signed_apply, map_add, hsign,
    homSectionOnOpen_map, hid, Category.id_comp, Category.comp_id]
  rfl

/-- The section comparison intertwines both maps of complexes. -/
theorem signedHomSections_naturality (U : X.Opens)
    {A A' B B' : Complex X} (f : A' ⟶ A) (g : B ⟶ B') :
    (underlyingSections U).map (signedHomMap f g) ≫ (signedHomSectionsIso U A' B').hom =
      (signedHomSectionsIso U A B).hom ≫
        ordinaryMap ((onOpenComplex U).map f) ((onOpenComplex U).map g) := by
  apply HomologicalComplex.hom_ext
  intro r
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change homCochainSections U A' B' r ((homTermMap f g r).app U x) =
    ((Cochain.ofHom ((onOpenComplex U).map f)).comp (homCochainSections U A B r x)
      (zero_add r)).comp (Cochain.ofHom ((onOpenComplex U).map g)) (add_zero r)
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    homCochainSections_v, homCochainSections_v]
  have h := congr($(homTermMap_π f g r ⟨p, q, hpq⟩).app U x)
  change (Pi.π (homFactors A' B' r) ⟨p, q, hpq⟩).app U
      ((homTermMap f g r).app U x) = _ at h
  rw [h]
  exact homSectionOnOpen_map U (f.f p) (g.f q) _
end LocalSections

section SectionComponents


lemma homOnOpen_apply_explicit (U : X.Opens) (A B : X.Modules) (v : HomOn A B U)
    (V : U.toScheme.Opens) (y : Γ(A.restrict U.ι, V)) :
    (homOnOpen U A B (localMapEquiv A B U v)).app V y =
      (B.restrictAppIso U.ι V).inv (v.val.apply
        (Over.mk (homOfLE (x := U.ι ''ᵁ V) (y := U) (U.ι_image_le V)))
        ((A.restrictAppIso U.ι V).hom y)) := by
  rfl

/-- Evaluation of the projected sheaf Hom section is the corresponding restricted map. -/
lemma signedHomSections_component (U : X.Opens) (A B : Complex X) (r : ℤ)
    (t : Triplet r) (x : Γ((signedHomComplex A B).X r, U)) :
    ∃ v : HomOn (A.X t.p) (B.X t.q) U,
      (Pi.π (homFactors A B r) t).app U x = (homToSheaf (A.X t.p) (B.X t.q)).app (op U) v ∧
      ∀ (V : U.toScheme.Opens) (y : Γ((A.X t.p).restrict U.ι, V)),
        (Cochain.v ((signedHomSectionsIso U A B).hom.f r x) t.p t.q t.hpq).app V y =
          ((B.X t.q).restrictAppIso U.ι V).inv (v.val.apply
            (Over.mk (homOfLE (x := U.ι ''ᵁ V) (y := U) (U.ι_image_le V)))
            (((A.X t.p).restrictAppIso U.ι V).hom y)) := by
  let M := A.X t.p
  let N := B.X t.q
  let x' := (Pi.π (homFactors A B r) t).app U x
  haveI : IsIso (homToSheaf M N) := LineBundles.homSections X M N
  let E := PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)
  let e := E.mapIso (asIso (homToSheaf M N))
  obtain ⟨v, hv⟩ : ∃ v : HomOn M N U, (homToSheaf M N).app (op U) v = x' :=
    e.toLinearEquiv.surjective x'
  refine ⟨v, hv.symm, ?_⟩
  intro V y
  change ((homCochainSections U A B r x).v t.p t.q t.hpq).app V y = _
  rw [homCochainSections_v]
  change (homSectionOnOpen M N U x').app V y = _
  rw [← hv]
  have he : homSectionOnOpen M N U ((homToSheaf M N).app (op U) v) =
      homOnOpen U M N (localMapEquiv M N U v) :=
    congrArg (fun z : HomOn M N U => homOnOpen U M N (localMapEquiv M N U z))
      (e.toLinearEquiv.symm_apply_apply v)
  rw [he]
  exact homOnOpen_apply_explicit U M N v V y

end SectionComponents


@[reassoc] lemma signedHomComplex_d_π (A B : Complex X) (r s : ℤ) (h : r + 1 = s)
    (p q q₀ : ℤ) (hpq : p + s = q) (hq₀ : p + r = q₀) :
    (signedHomComplex A B).d r s ≫ Pi.π (homFactors A B s) ⟨p, q, hpq⟩ =
      (Pi.π (homFactors A B r) ⟨p, q₀, hq₀⟩ ≫ homMap (𝟙 _) (B.d q₀ q)) +
      s.negOnePow • (Pi.π (homFactors A B r) ⟨p + 1, q, by omega⟩ ≫
        homMap (A.d p (p + 1)) (𝟙 _)) :=
  homDifferential_component A B r s h p q q₀ hpq hq₀

@[reassoc] private lemma homDifferential_components (A B : Complex X) (r s : ℤ)
    (h : r + 1 = s) (p q q₀ p₁ : ℤ) (hpq : p + s = q) (hq₀ : p + r = q₀)
    (hp₁ : p + 1 = p₁) :
    homDifferential A B r s ≫ Pi.π (homFactors A B s) ⟨p, q, hpq⟩ =
      (Pi.π (homFactors A B r) ⟨p, q₀, hq₀⟩ ≫ homMap (𝟙 _) (B.d q₀ q)) +
      s.negOnePow • (Pi.π (homFactors A B r) ⟨p₁, q, by omega⟩ ≫
        homMap (A.d p p₁) (𝟙 _)) := by
  subst p₁
  exact homDifferential_component A B r s h p q q₀ hpq hq₀

@[reassoc] lemma signedHomMap_f_π {A A' B B' : Complex X}
    (f : A' ⟶ A) (g : B ⟶ B') (r : ℤ) (t : Triplet r) :
    (signedHomMap f g).f r ≫ Pi.π (homFactors A' B' r) t =
      Pi.π (homFactors A B r) t ≫ homMap (f.f t.p) (g.f t.q) :=
  homTermMap_π f g r t


section Restriction

open CategoryTheory.Preadditive
open private restrictPresheaf restrictAssociatedIso restrictAssociatedIso_naturality
  restrictHomPresheafIso sheafifyIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

@[reassoc] private lemma homRestrict_naturality (U : X.Opens) {A A' B B' : X.Modules}
    (f : A' ⟶ A) (g : B ⟶ B') :
    (onOpen U).map (homMap f g) ≫ (LineBundles.homRestrictIso U.ι A' B').hom =
      (LineBundles.homRestrictIso U.ι A B).hom ≫
        homMap ((onOpen U).map f) ((onOpen U).map g) := by
  have h : (restrictPresheaf U.ι).map (homPresheafMap f g) ≫
        (restrictHomPresheafIso U.ι A' B').hom =
      (restrictHomPresheafIso U.ι A B).hom ≫
        homPresheafMap ((onOpen U).map f) ((onOpen U).map g) := by
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply homOn_ext
    intros
    rfl
  have hn := restrictAssociatedIso_naturality U.ι (homPresheafMap f g)
  let E := restrictAssociatedIso U.ι (homPresheaf A B)
  let E' := restrictAssociatedIso U.ι (homPresheaf A' B')
  let F := sheafification U.toScheme
  have he : (onOpen U).map (homMap f g) ≫ E'.inv =
      E.inv ≫ F.map ((restrictPresheaf U.ι).map (homPresheafMap f g)) := by
    calc
      _ = E.inv ≫ (E.hom ≫ (onOpen U).map (homMap f g)) ≫ E'.inv := by simp
      _ = _ := by
        have hn' : F.map ((restrictPresheaf U.ι).map (homPresheafMap f g)) ≫ E'.hom =
            E.hom ≫ (onOpen U).map (homMap f g) := hn
        rw [← hn']
        simp
  change (onOpen U).map (homMap f g) ≫
        (E'.inv ≫ F.map (restrictHomPresheafIso U.ι A' B').hom) =
      (E.inv ≫ F.map (restrictHomPresheafIso U.ι A B).hom) ≫
        F.map (homPresheafMap ((onOpen U).map f) ((onOpen U).map g))
  rw [← Category.assoc, he]
  simp only [Category.assoc, ← Functor.map_comp, h]

private def restrictHomTermIso (U : X.Opens) (A B : Complex X) (r : ℤ) :
    (onOpen U).obj (homTerm A B r) ≅
      homTerm ((onOpenComplex U).obj A) ((onOpenComplex U).obj B) r := by
  let F := AdvancedHomologicalAlgebra.SheafTheory.restriction X.ringCatSheaf U
  let e : F ≅ onOpen U := Scheme.Modules.overFunctorEquiv U
  letI : (onOpen U).IsRightAdjoint :=
    ⟨_, ⟨(Adjunction.ofIsRightAdjoint F).ofNatIsoRight e⟩⟩
  exact PreservesProduct.iso (onOpen U) (homFactors A B r) ≪≫
    Pi.mapIso (fun t => LineBundles.homRestrictIso U.ι (A.X t.p) (B.X t.q))

@[reassoc] private lemma restrictHomTermIso_π (U : X.Opens) (A B : Complex X) (r : ℤ)
    (t : Triplet r) :
    (restrictHomTermIso U A B r).hom ≫
        Pi.π (homFactors ((onOpenComplex U).obj A) ((onOpenComplex U).obj B) r) t =
      (onOpen U).map (Pi.π (homFactors A B r) t) ≫
        (LineBundles.homRestrictIso U.ι (A.X t.p) (B.X t.q)).hom := by
  simp only [restrictHomTermIso, Iso.trans_hom, Category.assoc, Pi.mapIso_hom_π,
    PreservesProduct.iso_hom, piComparison_comp_π_assoc]

/-- The signed Hom complex restricts to the one formed from the restricted complexes. -/
def restrictSignedHomIso (U : X.Opens) (A B : Complex X) :
    (onOpenComplex U).obj (signedHomComplex A B) ≅
      signedHomComplex ((onOpenComplex U).obj A) ((onOpenComplex U).obj B) := by
  refine HomologicalComplex.Hom.isoOfComponents (restrictHomTermIso U A B) ?_
  intro r s hrs
  have h : r + 1 = s := by simpa [ComplexShape.up] using hrs
  apply Pi.hom_ext
  rintro ⟨p,q,hpq⟩
  let A' := (onOpenComplex U).obj A
  let B' := (onOpenComplex U).obj B
  change ((restrictHomTermIso U A B r).hom ≫ homDifferential A' B' r s) ≫
      Pi.π (homFactors A' B' s) ⟨p,q,hpq⟩ =
    ((onOpen U).map (homDifferential A B r s) ≫ (restrictHomTermIso U A B s).hom) ≫
      Pi.π (homFactors A' B' s) ⟨p,q,hpq⟩
  dsimp only [A', B']
  simp only [Category.assoc, homDifferential_π _ _ r s h p q hpq,
    comp_add, Linear.comp_units_smul, restrictHomTermIso_π_assoc, restrictHomTermIso_π]
  rw [← Functor.map_comp_assoc, homDifferential_π A B r s h p q hpq]
  simp only [Functor.map_add, Functor.map_units_smul, Functor.map_comp, add_comp,
    Linear.units_smul_comp, Category.assoc, homRestrict_naturality]
  rfl

/-- Open restriction is natural in both complex arguments. -/
def restrictSignedHomNatIso (U : X.Opens) :
    signedHomFunctor X ⋙ onOpenComplex U ≅
      ((onOpenComplex U).op.prod (onOpenComplex U)) ⋙ signedHomFunctor U.toScheme := by
  refine NatIso.ofComponents (fun K => restrictSignedHomIso U K.1.unop K.2) ?_
  rintro ⟨A,B⟩ ⟨A',B'⟩ ⟨f,g⟩
  apply HomologicalComplex.hom_ext
  intro r
  apply Pi.hom_ext
  intro t
  let f' := f.unop
  change ((_ : (onOpen U).obj (homTerm A.unop B r) ⟶ _) ≫
      (restrictHomTermIso U A'.unop B' r).hom) ≫ Pi.π _ t =
    ((restrictHomTermIso U A.unop B r).hom ≫
      (signedHomMap ((onOpenComplex U).map f') ((onOpenComplex U).map g)).f r) ≫ Pi.π _ t
  change ((onOpen U).map ((signedHomMap f' g).f r) ≫
      (restrictHomTermIso U A'.unop B' r).hom) ≫ Pi.π _ t = _
  simp only [Category.assoc, restrictHomTermIso_π, signedHomMap_f_π, restrictHomTermIso_π_assoc]
  rw [← Functor.map_comp_assoc, signedHomMap_f_π]
  simp only [Functor.map_comp, Category.assoc, homRestrict_naturality]
  rfl

end Restriction


section Homotopies

open CategoryTheory.Preadditive

lemma homMap_add_left {A A' B B' : X.Modules} (a a' : A' ⟶ A) (b : B ⟶ B') :
    homMap (a + a') b = homMap a b + homMap a' b := by
  rw [homMap, homMap, homMap, ← Functor.map_add]
  congr 1
  ext U v
  apply homOn_ext
  intro V x
  change b.app V.left (v.val.app (op V) (a.app V.left x + a'.app V.left x)) =
    b.app V.left (v.val.app (op V) (a.app V.left x)) +
      b.app V.left (v.val.app (op V) (a'.app V.left x))
  rw [(ConcreteCategory.hom (v.val.app (op V))).map_add,
    (ConcreteCategory.hom (b.app V.left)).map_add]

lemma homMap_add_right {A A' B B' : X.Modules} (a : A' ⟶ A) (b b' : B ⟶ B') :
    homMap a (b + b') = homMap a b + homMap a b' := by
  rw [homMap, homMap, homMap, ← Functor.map_add]
  congr 1

private def homPrecompAdd {A A' B B' : X.Modules} (b : B ⟶ B') :
    (A' ⟶ A) →+ (internalHom A B ⟶ internalHom A' B') where
  toFun a := homMap a b
  map_zero' := homMap_zero_left b
  map_add' a a' := homMap_add_left a a' b

private def homPostcompAdd {A A' B B' : X.Modules} (a : A' ⟶ A) :
    (B ⟶ B') →+ (internalHom A B ⟶ internalHom A' B') where
  toFun b := homMap a b
  map_zero' := homMap_zero_right a
  map_add' b b' := homMap_add_right a b b'

@[simp] lemma homMap_units_smul_left {A A' B B' : X.Modules}
    (n : ℤˣ) (a : A' ⟶ A) (b : B ⟶ B') :
    homMap (n • a) b = n • homMap a b :=
  map_zsmul (homPrecompAdd b) (n : ℤ) a

@[simp] lemma homMap_units_smul_right {A A' B B' : X.Modules}
    (n : ℤˣ) (a : A' ⟶ A) (b : B ⟶ B') :
    homMap a (n • b) = n • homMap a b :=
  map_zsmul (homPostcompAdd a) (n : ℤ) b

private lemma intUnits_neg_smul {G : Type*} [AddCommGroup G] (n : ℤˣ) (x : G) :
    (-n) • x = -(n • x) := neg_zsmul x (n : ℤ)

private def postHomotopyTerm {B B' : Complex X} {g g' : B ⟶ B'}
    (A : Complex X) (h : Homotopy g g') (r s : ℤ) :
    homTerm A B r ⟶ homTerm A B' s :=
  if hrs : s + 1 = r then
    Pi.lift fun t =>
      Pi.π (homFactors A B r) ⟨t.p, t.q + 1, by have := t.hpq; omega⟩ ≫
        homMap (𝟙 _) (h.hom (t.q + 1) t.q)
  else 0

@[reassoc] private lemma postHomotopyTerm_π {B B' : Complex X} {g g' : B ⟶ B'}
    (A : Complex X) (h : Homotopy g g') (r s : ℤ) (hrs : s + 1 = r) (t : Triplet s) :
    postHomotopyTerm A h r s ≫ Pi.π (homFactors A B' s) t =
      Pi.π (homFactors A B r) ⟨t.p, t.q + 1, by have := t.hpq; omega⟩ ≫
        homMap (𝟙 _) (h.hom (t.q + 1) t.q) := by
  simp only [postHomotopyTerm, dite_eq_left hrs, Pi.lift_comp_π]

@[reassoc] private lemma postHomotopyTerm_component {B B' : Complex X} {g g' : B ⟶ B'}
    (A : Complex X) (h : Homotopy g g') (r s : ℤ) (hrs : s + 1 = r)
    (t : Triplet s) (q₁ : ℤ) (hq : t.q + 1 = q₁) :
    postHomotopyTerm A h r s ≫ Pi.π (homFactors A B' s) t =
      Pi.π (homFactors A B r) ⟨t.p, q₁, by have := t.hpq; omega⟩ ≫
        homMap (𝟙 _) (h.hom q₁ t.q) := by
  subst q₁
  exact postHomotopyTerm_π A h r s hrs t

private def signedHomPostHomotopy {B B' : Complex X} {g g' : B ⟶ B'}
    (A : Complex X) (h : Homotopy g g') :
    Homotopy (signedHomMap (𝟙 A) g) (signedHomMap (𝟙 A) g') where
  hom := postHomotopyTerm A h
  zero r s hrs := dite_eq_right (by simpa [ComplexShape.up] using hrs)
  comm r := by
    rw [dNext_eq _ (i' := r + 1) rfl,
      prevD_eq _ (j' := r - 1) (show r - 1 + 1 = r by omega)]
    apply Pi.hom_ext
    rintro ⟨p,q,hpq⟩
    simp only [add_comp, Category.assoc, signedHomMap_f_π,
      HomologicalComplex.id_f, postHomotopyTerm_π A h (r + 1) r rfl,
      signedHomComplex_d_π A B' (r-1) r (by omega) p q (q-1) hpq (by omega),
      comp_add, Linear.comp_units_smul]
    rw [signedHomComplex_d_π_assoc A B r (r+1) rfl p (q+1) q (by omega) hpq,
      postHomotopyTerm_component_assoc A h r (r-1) (by omega) ⟨p,q-1,by omega⟩ q (show q - 1 + 1 = q by omega),
      postHomotopyTerm_π_assoc A h r (r-1) (by omega) ⟨p+1,q,by omega⟩]
    have hq : q - 1 + 1 = q := by omega
    rw [h.comm q, dNext_eq _ (i' := q+1) rfl,
      prevD_eq _ (j' := q-1) hq]
    simp only [add_comp, Linear.units_smul_comp, Category.assoc, homMap_comp,
      Category.id_comp, Category.comp_id, homMap_add_right, comp_add]
    rw [Int.negOnePow_succ, intUnits_neg_smul]
    abel

private def preHomotopyTerm {A A' : Complex X} {f f' : A' ⟶ A}
    (B : Complex X) (h : Homotopy f f') (r s : ℤ) :
    homTerm A B r ⟶ homTerm A' B s :=
  if hrs : s + 1 = r then
    Pi.lift fun t =>
      r.negOnePow • (Pi.π (homFactors A B r) ⟨t.p - 1, t.q, by have := t.hpq; omega⟩ ≫
        homMap (h.hom t.p (t.p - 1)) (𝟙 _))
  else 0

@[reassoc] private lemma preHomotopyTerm_π {A A' : Complex X} {f f' : A' ⟶ A}
    (B : Complex X) (h : Homotopy f f') (r s : ℤ) (hrs : s + 1 = r) (t : Triplet s) :
    preHomotopyTerm B h r s ≫ Pi.π (homFactors A' B s) t =
      r.negOnePow • (Pi.π (homFactors A B r) ⟨t.p - 1, t.q, by have := t.hpq; omega⟩ ≫
        homMap (h.hom t.p (t.p - 1)) (𝟙 _)) := by
  simp only [preHomotopyTerm, dite_eq_left hrs, Pi.lift_comp_π]

@[reassoc] private lemma preHomotopyTerm_component {A A' : Complex X} {f f' : A' ⟶ A}
    (B : Complex X) (h : Homotopy f f') (r s : ℤ) (hrs : s + 1 = r)
    (t : Triplet s) (p₀ : ℤ) (hp : t.p - 1 = p₀) :
    preHomotopyTerm B h r s ≫ Pi.π (homFactors A' B s) t =
      r.negOnePow • (Pi.π (homFactors A B r) ⟨p₀, t.q, by have := t.hpq; omega⟩ ≫
        homMap (h.hom t.p p₀) (𝟙 _)) := by
  subst p₀
  exact preHomotopyTerm_π B h r s hrs t

private def signedHomPreHomotopy {A A' : Complex X} {f f' : A' ⟶ A}
    (B : Complex X) (h : Homotopy f f') :
    Homotopy (signedHomMap f (𝟙 B)) (signedHomMap f' (𝟙 B)) where
  hom := preHomotopyTerm B h
  zero r s hrs := dite_eq_right (by simpa [ComplexShape.up] using hrs)
  comm r := by
    rw [dNext_eq _ (i' := r + 1) rfl,
      prevD_eq _ (j' := r - 1) (show r - 1 + 1 = r by omega)]
    apply Pi.hom_ext
    rintro ⟨p,q,hpq⟩
    simp only [add_comp, Category.assoc, signedHomMap_f_π,
      HomologicalComplex.id_f, preHomotopyTerm_π B h (r + 1) r rfl,
      signedHomComplex_d_π A' B (r-1) r (by omega) p q (q-1) hpq (by omega),
      comp_add, Linear.comp_units_smul]
    have hd := homDifferential_components_assoc A B r (r+1) rfl (p-1) q (q-1) p
      (by omega) (by omega) (by omega) (homMap (h.hom p (p-1)) (𝟙 (B.X q)))
    change (signedHomComplex A B).d r (r+1) ≫ _ = _ at hd
    rw [hd,
      preHomotopyTerm_π_assoc B h r (r-1) (by omega) ⟨p,q-1,by omega⟩,
      preHomotopyTerm_component_assoc B h r (r-1) (by omega) ⟨p+1,q,by omega⟩ p (show p + 1 - 1 = p by omega)]
    have hp : p - 1 + 1 = p := by omega
    rw [h.comm p, dNext_eq _ (i' := p+1) rfl,
      prevD_eq _ (j' := p-1) hp]
    simp only [add_comp, Linear.units_smul_comp, Category.assoc,
      homMap_comp, Category.id_comp, Category.comp_id, Linear.comp_units_smul,
      smul_add, smul_smul, Int.units_mul_self, one_smul,
      homMap_add_left, comp_add]
    simp only [Int.negOnePow_succ, intUnits_neg_smul]
    abel

private lemma signedHomMap_comp {A A' A'' B B' B'' : Complex X}
    (f : A' ⟶ A) (f' : A'' ⟶ A') (g : B ⟶ B') (g' : B' ⟶ B'') :
    signedHomMap f g ≫ signedHomMap f' g' = signedHomMap (f' ≫ f) (g ≫ g') := by
  have h := (signedHomFunctor X).map_comp
    (X := (op A, B)) (Y := (op A', B')) (Z := (op A'', B'')) (f.op,g) (f'.op,g')
  exact h.symm

/-- The maps of the signed model depend only on the homotopy classes of both arguments. -/
def signedHomHomotopy {A A' B B' : Complex X} {f f' : A' ⟶ A} {g g' : B ⟶ B'}
    (hf : Homotopy f f') (hg : Homotopy g g') :
    Homotopy (signedHomMap f g) (signedHomMap f' g') := by
  have h₁ := (signedHomPreHomotopy B hf).compRight (signedHomMap (𝟙 A') g)
  have h₂ := (signedHomPostHomotopy A' hg).compLeft (signedHomMap f' (𝟙 B))
  simp only [signedHomMap_comp, Category.id_comp] at h₁ h₂
  exact h₁.trans h₂

end Homotopies


section Unit

open CategoryTheory.Preadditive
open private homPresheafUnitIso sheafifyCounitIso sheafifyIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private lemma homUnitIso_onHomOn (B : X.Modules) (U : X.Opens)
    (v : HomOn (unit X) B U) :
    (LineBundles.homUnitIso B).hom.app U ((homToSheaf (unit X) B).app (op U) v) =
      v.val.apply (Over.mk (𝟙 U)) (1 : Γ(X, U)) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let f := (homPresheafUnitIso B).hom
  have h : homToSheaf (unit X) B ≫ (LineBundles.homUnitIso B).hom.val = f := by
    let G := SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)
    change adj.unit.app _ ≫ G.map ((sheafification X).map f ≫ adj.counit.app B) = f
    let e := adj.homEquiv (homPresheaf (unit X) B) B
    calc
      _ = e ((sheafification X).map f ≫ adj.counit.app B) := (adj.homEquiv_unit _ _ _).symm
      _ = e (e.symm f) := congrArg e (adj.homEquiv_counit _ _ f).symm
      _ = f := e.apply_symm_apply f
  exact congr($(h).app (op U) v)

private lemma homUnitIso_naturality {B B' : X.Modules} (g : B ⟶ B') :
    homMap (𝟙 (unit X)) g ≫ (LineBundles.homUnitIso B').hom =
      (LineBundles.homUnitIso B).hom ≫ g := by
  ext U x
  haveI : IsIso (homToSheaf (unit X) B) := LineBundles.homSections X (unit X) B
  let e := (PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)).mapIso
    (asIso (homToSheaf (unit X) B))
  obtain ⟨v, rfl⟩ : ∃ v : HomOn (unit X) B U, (homToSheaf (unit X) B).app (op U) v = x :=
    e.toLinearEquiv.surjective x
  change (LineBundles.homUnitIso B').hom.app U
      ((homMap (𝟙 (unit X)) g).app U ((homToSheaf (unit X) B).app (op U) v)) =
    g.app U ((LineBundles.homUnitIso B).hom.app U ((homToSheaf (unit X) B).app (op U) v))
  rw [homMap_app, homUnitIso_onHomOn, homUnitIso_onHomOn]
  rfl

private lemma isZero_homLeft {A B : X.Modules} (h : IsZero A) :
    IsZero (internalHom A B) := by
  rw [IsZero.iff_id_eq_zero, ← homMap_id, h.eq_of_src (𝟙 A) 0, homMap_zero_left]

private def unitTermIso (B : Complex X) (r : ℤ) :
    homTerm (unitComplex X) B r ≅ B.X r := by
  classical
  let E := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (unit X)
  let t : Triplet r := ⟨0,r,zero_add r⟩
  let P := homFactors (unitComplex X) B r
  let e := LineBundles.internalHomIso E (Iso.refl (B.X r)) ≪≫ LineBundles.homUnitIso (B.X r)
  let k (i : Triplet r) : P t ⟶ P i :=
    if h : t = i then (eqToIso (congrArg P h)).hom else 0
  have hk : Pi.lift k ≫ Pi.π P t = 𝟙 _ := by
    rw [Pi.lift_comp_π]
    simp [k]
  refine ⟨Pi.π P t ≫ e.hom, e.inv ≫ Pi.lift k, ?_, ?_⟩
  · apply Pi.hom_ext
    intro i
    by_cases hi : t = i
    · subst i
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp]
      change Pi.π P t ≫ Pi.lift k ≫ Pi.π P t = Pi.π P t
      rw [hk, Category.comp_id]
    · have hip : i.p ≠ 0 := by
        intro h
        rcases i with ⟨p,q,hq⟩
        change p = 0 at h
        subst p
        simp only [zero_add] at hq
        exact hi (by cases hq; rfl)
      have hz : IsZero (P i) := isZero_homLeft
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (unit X) i.p hip)
      exact hz.eq_of_tgt _ _
  · rw [Category.assoc, ← Category.assoc (Pi.lift k), hk, Category.id_comp, Iso.inv_hom_id]

private lemma unitTermIso_hom (B : Complex X) (r : ℤ) :
    (unitTermIso B r).hom =
      Pi.π (homFactors (unitComplex X) B r) ⟨0,r,zero_add r⟩ ≫
        homMap (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (unit X)).inv (𝟙 _) ≫
        (LineBundles.homUnitIso (B.X r)).hom := rfl

/-- Evaluating the structure module in degree zero at one gives the coefficient complex. -/
def signedHomUnitIso (B : Complex X) : signedHomComplex (unitComplex X) B ≅ B := by
  refine HomologicalComplex.Hom.isoOfComponents (unitTermIso B) ?_
  intro r s hrs
  have h : r + 1 = s := by simpa [ComplexShape.up] using hrs
  simp only [unitTermIso_hom, Category.assoc]
  rw [signedHomComplex_d_π_assoc (unitComplex X) B r s h 0 s r (zero_add s) (zero_add r)]
  simp only [unitComplex, CochainComplex.singleFunctor, HomologicalComplex.single_obj_d,
    homMap_zero_left, comp_zero, smul_zero, add_zero]
  rw [← homUnitIso_naturality]
  simp only [Category.assoc, homMap_comp_assoc, Category.comp_id, Category.id_comp]

lemma signedHomUnit_component (B : Complex X) (r : ℤ) (U : X.Opens)
    (x : Γ((signedHomComplex (unitComplex X) B).X r, U)) :
    ∃ v : HomOn (unit X) (B.X r) U,
      ((Pi.π (homFactors (unitComplex X) B r) ⟨0, r, zero_add r⟩ ≫
        homMap (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (unit X)).inv (𝟙 _)).app U x) =
        (homToSheaf (unit X) (B.X r)).app (op U) v ∧
      ((signedHomUnitIso B).hom.f r).app U x = v.val.apply (Over.mk (𝟙 U)) (1 : Γ(X, U)) := by
  let y := (Pi.π (homFactors (unitComplex X) B r) ⟨0, r, zero_add r⟩ ≫
    homMap (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (unit X)).inv (𝟙 _)).app U x
  haveI : IsIso (homToSheaf (unit X) (B.X r)) := LineBundles.homSections X (unit X) (B.X r)
  let e := (PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)).mapIso
    (asIso (homToSheaf (unit X) (B.X r)))
  obtain ⟨v, hv⟩ : ∃ v : HomOn (unit X) (B.X r) U,
      (homToSheaf (unit X) (B.X r)).app (op U) v = y := e.toLinearEquiv.surjective y
  refine ⟨v, hv.symm, ?_⟩
  change (unitTermIso B r).hom.app U x = _
  rw [unitTermIso_hom, ← Category.assoc]
  change (LineBundles.homUnitIso (B.X r)).hom.app U y = _
  rw [← hv, homUnitIso_onHomOn]

end Unit


section Shifts

open CategoryTheory.Preadditive

private def rightShiftIndex (a r : ℤ) : Triplet r ≃ Triplet (r + a) where
  toFun t := ⟨t.p, t.q + a, by have := t.hpq; omega⟩
  invFun t := ⟨t.p, t.q - a, by have := t.hpq; omega⟩
  left_inv t := by rcases t with ⟨p,q,hq⟩; simp
  right_inv t := by rcases t with ⟨p,q,hq⟩; simp

private def leftShiftIndex (a r : ℤ) : Triplet r ≃ Triplet (r + -a) where
  toFun t := ⟨t.p + a, t.q, by have := t.hpq; omega⟩
  invFun t := ⟨t.p - a, t.q, by have := t.hpq; omega⟩
  left_inv t := by rcases t with ⟨p,q,hq⟩; simp
  right_inv t := by rcases t with ⟨p,q,hq⟩; simp

private def rightShiftTermIso (A B : Complex X) (a r : ℤ) :
    homTerm A B (r + a) ≅ homTerm A (B⟦a⟧) r :=
  (Pi.reindex (rightShiftIndex a r) (homFactors A B (r + a))).symm

@[reassoc] private lemma rightShiftTermIso_π (A B : Complex X) (a r : ℤ) (t : Triplet r) :
    (rightShiftTermIso A B a r).hom ≫ Pi.π (homFactors A (B⟦a⟧) r) t =
      Pi.π (homFactors A B (r + a)) ⟨t.p, t.q + a, by have := t.hpq; omega⟩ :=
  Pi.reindex_inv_π (rightShiftIndex a r) (homFactors A B _) t

private def leftShiftTermIso (A B : Complex X) (a r : ℤ) :
    homTerm A B (r + -a) ≅ homTerm (A⟦a⟧) B r := by
  let e : homTerm A B (r + -a) ≅ homTerm (A⟦a⟧) B r :=
    (Pi.reindex (leftShiftIndex a r) (homFactors A B (r + -a))).symm
  let n := (a * r + (a * (a - 1)) / 2).negOnePow
  refine ⟨n • e.hom, n • e.inv, ?_, ?_⟩
  · simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self]
  · simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self]

@[reassoc] private lemma leftShiftTermIso_π (A B : Complex X) (a r : ℤ) (t : Triplet r) :
    (leftShiftTermIso A B a r).hom ≫ Pi.π (homFactors (A⟦a⟧) B r) t =
      (a * r + (a * (a - 1)) / 2).negOnePow •
        Pi.π (homFactors A B (r + -a)) ⟨t.p + a, t.q, by have := t.hpq; omega⟩ := by
  rw [leftShiftTermIso, Linear.units_smul_comp]
  congr 1
  exact Pi.reindex_inv_π (leftShiftIndex a r) (homFactors A B _) t

/-- Reindexing a shift in the coefficient complex. -/
def signedHomRightShiftIso (A B : Complex X) (a : ℤ) :
    (signedHomComplex A B)⟦a⟧ ≅ signedHomComplex A (B⟦a⟧) := by
  refine HomologicalComplex.Hom.isoOfComponents (rightShiftTermIso A B a) ?_
  intro r s hrs
  have h : r + 1 = s := by simpa [ComplexShape.up] using hrs
  apply Pi.hom_ext
  rintro ⟨p,q,hpq⟩
  change ((rightShiftTermIso A B a r).hom ≫ homDifferential A (B⟦a⟧) r s) ≫
      Pi.π (homFactors A (B⟦a⟧) s) ⟨p,q,hpq⟩ =
    ((a.negOnePow • homDifferential A B (r+a) (s+a)) ≫ (rightShiftTermIso A B a s).hom) ≫
      Pi.π (homFactors A (B⟦a⟧) s) ⟨p,q,hpq⟩
  simp only [Category.assoc, homDifferential_π A (B⟦a⟧) r s h p q hpq,
    comp_add, Linear.comp_units_smul, Linear.units_smul_comp, rightShiftTermIso_π,
    rightShiftTermIso_π_assoc]
  rw [homDifferential_component A B (r+a) (s+a) (by omega) p (q+a) (p+r+a)
    (by omega) (by omega)]
  have hsign : a.negOnePow * (s+a).negOnePow = s.negOnePow := by
    rw [add_comm s a, Int.negOnePow_add, ← mul_assoc, Int.units_mul_self, one_mul]
  simp only [CochainComplex.shiftFunctor_obj_d', homMap_units_smul_right, Linear.comp_units_smul,
    smul_add, smul_smul, hsign]
  rfl

/-- Reindexing a shift in the source, with the Hom-complex normalization. -/
def signedHomLeftShiftIso (A B : Complex X) (a : ℤ) :
    (signedHomComplex A B)⟦-a⟧ ≅ signedHomComplex (A⟦a⟧) B := by
  refine HomologicalComplex.Hom.isoOfComponents (leftShiftTermIso A B a) ?_
  intro r s hrs
  have h : r + 1 = s := by simpa [ComplexShape.up] using hrs
  apply Pi.hom_ext
  rintro ⟨p,q,hpq⟩
  change ((leftShiftTermIso A B a r).hom ≫ homDifferential (A⟦a⟧) B r s) ≫
      Pi.π (homFactors (A⟦a⟧) B s) ⟨p,q,hpq⟩ =
    (((-a).negOnePow • homDifferential A B (r + -a) (s + -a)) ≫
      (leftShiftTermIso A B a s).hom) ≫ Pi.π (homFactors (A⟦a⟧) B s) ⟨p,q,hpq⟩
  simp only [Category.assoc, homDifferential_π (A⟦a⟧) B r s h p q hpq,
    comp_add, Linear.comp_units_smul, Linear.units_smul_comp, leftShiftTermIso_π,
    leftShiftTermIso_π_assoc]
  rw [homDifferential_components A B (r + -a) (s + -a) (by omega) (p+a) q (p+r)
    (p+1+a) (by omega) (by omega) (by omega)]
  simp only [CochainComplex.shiftFunctor_obj_d', homMap_units_smul_left, Linear.comp_units_smul,
    smul_add, smul_smul, Int.negOnePow_neg, ← Int.negOnePow_add]
  have h₁ : a * r + (a * (a - 1)) / 2 = a + (a * s + (a * (a - 1)) / 2) - 2*a := by
    rw [← h, mul_add, mul_one]; omega
  have hsign : (a * r + (a * (a - 1)) / 2).negOnePow =
      (a + (a * s + (a * (a - 1)) / 2)).negOnePow := by
    have hdouble : (2 * a).negOnePow = 1 := by
      rw [two_mul, Int.negOnePow_add, Int.units_mul_self]
    rw [h₁, sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, hdouble, mul_one]
  rw [hsign]
  have ht : s + (a * r + (a * (a - 1)) / 2 + a) =
      a + (a * s + (a * (a - 1)) / 2 + (s + -a)) := by
    rw [← h, mul_add, mul_one]
    omega
  rw [ht]
  rfl

end Shifts


section Cones

open CategoryTheory.Preadditive CochainComplex CochainComplex.mappingCone

set_option allowUnsafeReducibility true in
attribute [local reducible] signedHomComplex Cocycle

private lemma homMap_neg_left {A A' B B' : X.Modules} (a : A' ⟶ A) (b : B ⟶ B') :
    homMap (-a) b = -homMap a b := map_neg (homPrecompAdd b) a

private lemma homMap_neg_right {A A' B B' : X.Modules} (a : A' ⟶ A) (b : B ⟶ B') :
    homMap a (-b) = -homMap a b := map_neg (homPostcompAdd a) b

private lemma cone_degree_id {B C : Complex X} (f : B ⟶ C) (q j : ℤ) (hj : q+1=j) :
    (fst f).1.v q j hj ≫ (inl f).v j q (by omega) +
      (snd f).v q q (add_zero q) ≫ (inr f).f q = 𝟙 _ := by
  apply ext_to f q j hj <;> simp [add_comp, Category.assoc]

private lemma rightConeHom_ext {A B C : Complex X} (f : B ⟶ C) (r : ℤ) {T : X.Modules}
    {l k : T ⟶ homTerm A (mappingCone f) r}
    (h₁ : ∀ t : Triplet r,
      l ≫ Pi.π (homFactors A (mappingCone f) r) t ≫
          homMap (𝟙 _) ((fst f).1.v t.q (t.q+1) rfl) =
        k ≫ Pi.π (homFactors A (mappingCone f) r) t ≫
          homMap (𝟙 _) ((fst f).1.v t.q (t.q+1) rfl))
    (h₂ : ∀ t : Triplet r,
      l ≫ Pi.π (homFactors A (mappingCone f) r) t ≫
          homMap (𝟙 _) ((snd f).v t.q t.q (add_zero _)) =
        k ≫ Pi.π (homFactors A (mappingCone f) r) t ≫
          homMap (𝟙 _) ((snd f).v t.q t.q (add_zero _))) :
    l = k := by
  apply Pi.hom_ext
  intro t
  have h :
      homMap (𝟙 (A.X t.p)) ((fst f).1.v t.q (t.q+1) rfl) ≫
          homMap (𝟙 _) ((inl f).v (t.q+1) t.q (by omega)) +
        homMap (𝟙 (A.X t.p)) ((snd f).v t.q t.q (add_zero _)) ≫
          homMap (𝟙 _) ((inr f).f t.q) = 𝟙 _ := by
    simp only [homMap_comp, Category.id_comp, ← homMap_add_right, cone_degree_id, homMap_id]
  rw [← Category.comp_id (l ≫ Pi.π _ t), ← Category.comp_id (k ≫ Pi.π _ t), ← h]
  simp only [Category.assoc, comp_add]
  exact congrArg₂ (· + ·)
    (by simpa only [Category.assoc] using
      congrArg (· ≫ homMap (𝟙 (A.X t.p)) ((inl f).v (t.q+1) t.q (by omega))) (h₁ t))
    (by simpa only [Category.assoc] using
      congrArg (· ≫ homMap (𝟙 (A.X t.p)) ((inr f).f t.q)) (h₂ t))

private abbrev rightConeMap (A : Complex X) {B C : Complex X} (f : B ⟶ C) :=
  signedHomMap (𝟙 A) f

private def rightConeTermHom (A : Complex X) {B C : Complex X} (f : B ⟶ C) (r : ℤ) :
    (mappingCone (rightConeMap A f)).X r ⟶ homTerm A (mappingCone f) r :=
  Pi.lift fun t =>
    (fst (rightConeMap A f)).1.v r (r+1) rfl ≫
      Pi.π (homFactors A B (r+1)) ⟨t.p,t.q+1,by have := t.hpq; omega⟩ ≫
      homMap (𝟙 _) ((inl f).v (t.q+1) t.q (by omega)) +
    (snd (rightConeMap A f)).v r r (add_zero _) ≫
      Pi.π (homFactors A C r) t ≫ homMap (𝟙 _) ((inr f).f t.q)

@[reassoc] private lemma rightConeTermHom_fst (A : Complex X) {B C : Complex X}
    (f : B ⟶ C) (r : ℤ) (t : Triplet r) :
    rightConeTermHom A f r ≫ Pi.π (homFactors A (mappingCone f) r) t ≫
        homMap (𝟙 _) ((fst f).1.v t.q (t.q+1) rfl) =
      (fst (rightConeMap A f)).1.v r (r+1) rfl ≫
        Pi.π (homFactors A B (r+1)) ⟨t.p,t.q+1,by have := t.hpq; omega⟩ := by
  rw [← Category.assoc, rightConeTermHom, Pi.lift_comp_π]
  simp only [add_comp, Category.assoc, homMap_comp, Category.id_comp, inl_v_fst_v,
    inr_f_fst_v, homMap_id, homMap_zero_right, Category.comp_id, comp_zero, add_zero]

@[reassoc] private lemma rightConeTermHom_fst' (A : Complex X) {B C : Complex X}
    (f : B ⟶ C) (r : ℤ) (t : Triplet r) (q₁ : ℤ) (hq₁ : t.q + 1 = q₁) :
    rightConeTermHom A f r ≫ Pi.π (homFactors A (mappingCone f) r) t ≫
        homMap (𝟙 _) ((fst f).1.v t.q q₁ hq₁) =
      (fst (rightConeMap A f)).1.v r (r+1) rfl ≫
        Pi.π (homFactors A B (r+1)) ⟨t.p,q₁,by have := t.hpq; omega⟩ := by
  subst q₁
  exact rightConeTermHom_fst A f r t

@[reassoc] private lemma rightConeTermHom_snd (A : Complex X) {B C : Complex X}
    (f : B ⟶ C) (r : ℤ) (t : Triplet r) :
    rightConeTermHom A f r ≫ Pi.π (homFactors A (mappingCone f) r) t ≫
        homMap (𝟙 _) ((snd f).v t.q t.q (add_zero _)) =
      (snd (rightConeMap A f)).v r r (add_zero _) ≫ Pi.π (homFactors A C r) t := by
  rw [← Category.assoc, rightConeTermHom, Pi.lift_comp_π]
  simp only [add_comp, Category.assoc, homMap_comp, Category.id_comp, inl_v_snd_v,
    inr_f_snd_v, homMap_id, homMap_zero_right, Category.comp_id, comp_zero, zero_add]

private def rightConeTermInv (A : Complex X) {B C : Complex X} (f : B ⟶ C) (r : ℤ) :
    homTerm A (mappingCone f) r ⟶ (mappingCone (rightConeMap A f)).X r :=
  (Pi.lift fun t : Triplet (r+1) =>
    Pi.π (homFactors A (mappingCone f) r) ⟨t.p,t.q-1,by have := t.hpq; omega⟩ ≫
      homMap (𝟙 _) ((fst f).1.v (t.q-1) t.q (by omega))) ≫
      (inl (rightConeMap A f)).v (r+1) r (by omega) +
  (Pi.lift fun t : Triplet r =>
    Pi.π (homFactors A (mappingCone f) r) t ≫
      homMap (𝟙 _) ((snd f).v t.q t.q (add_zero _))) ≫
      (inr (rightConeMap A f)).f r

@[reassoc] private lemma rightConeTermInv_fst (A : Complex X) {B C : Complex X}
    (f : B ⟶ C) (r : ℤ) (t : Triplet (r+1)) :
    rightConeTermInv A f r ≫ (fst (rightConeMap A f)).1.v r (r+1) rfl ≫
        Pi.π (homFactors A B (r+1)) t =
      Pi.π (homFactors A (mappingCone f) r) ⟨t.p,t.q-1,by have := t.hpq; omega⟩ ≫
        homMap (𝟙 _) ((fst f).1.v (t.q-1) t.q (by omega)) := by
  simp only [rightConeTermInv, add_comp, Category.assoc, inl_v_fst_v_assoc, inr_f_fst_v_assoc,
    zero_comp, comp_zero, add_zero, Pi.lift_comp_π]

@[reassoc] private lemma rightConeTermInv_fst' (A : Complex X) {B C : Complex X}
    (f : B ⟶ C) (r : ℤ) (t : Triplet (r+1)) (q₀ : ℤ) (hq₀ : t.q - 1 = q₀) :
    rightConeTermInv A f r ≫ (fst (rightConeMap A f)).1.v r (r+1) rfl ≫
        Pi.π (homFactors A B (r+1)) t =
      Pi.π (homFactors A (mappingCone f) r) ⟨t.p,q₀,by have := t.hpq; omega⟩ ≫
        homMap (𝟙 _) ((fst f).1.v q₀ t.q (by omega)) := by
  subst q₀
  exact rightConeTermInv_fst A f r t

@[reassoc] private lemma rightConeTermInv_snd (A : Complex X) {B C : Complex X}
    (f : B ⟶ C) (r : ℤ) (t : Triplet r) :
    rightConeTermInv A f r ≫ (snd (rightConeMap A f)).v r r (add_zero _) ≫
        Pi.π (homFactors A C r) t =
      Pi.π (homFactors A (mappingCone f) r) t ≫ homMap (𝟙 _) ((snd f).v t.q t.q (add_zero _)) := by
  simp only [rightConeTermInv, add_comp, Category.assoc, inl_v_snd_v_assoc, inr_f_snd_v_assoc,
    zero_comp, comp_zero, zero_add, Pi.lift_comp_π]

private def rightConeTermIso (A : Complex X) {B C : Complex X} (f : B ⟶ C) (r : ℤ) :
    (mappingCone (rightConeMap A f)).X r ≅ homTerm A (mappingCone f) r where
  hom := rightConeTermHom A f r
  inv := rightConeTermInv A f r
  hom_inv_id := by
    apply ext_to (rightConeMap A f) r (r+1) rfl
    · apply Pi.hom_ext
      rintro ⟨p,q,hq⟩
      simp only [Category.assoc, rightConeTermInv_fst, Category.id_comp]
      exact rightConeTermHom_fst' A f r ⟨p,q-1,by omega⟩ q (show q - 1 + 1 = q by omega)
    · apply Pi.hom_ext
      intro t
      simp only [Category.assoc, rightConeTermInv_snd, rightConeTermHom_snd, Category.id_comp]
  inv_hom_id := by
    apply rightConeHom_ext f r
    · rintro ⟨p,q,hq⟩
      simp only [Category.assoc, rightConeTermHom_fst A f r ⟨p,q,hq⟩, Category.id_comp]
      exact rightConeTermInv_fst' A f r ⟨p,q+1,by omega⟩ q (show q + 1 - 1 = q by omega)
    · intro t
      simp only [Category.assoc, rightConeTermHom_snd, rightConeTermInv_snd, Category.id_comp]

/-- Hom in the target variable preserves a mapping cone with its two projections. -/
def signedHomRightConeIso (A : Complex X) {B C : Complex X} (f : B ⟶ C) :
    mappingCone (rightConeMap A f) ≅ signedHomComplex A (mappingCone f) := by
  refine HomologicalComplex.Hom.isoOfComponents (rightConeTermIso A f) ?_
  intro r s hrs
  have h : r+1=s := by simpa [ComplexShape.up] using hrs
  subst s
  let s := r + 1
  have h : r + 1 = s := rfl
  change rightConeTermHom A f r ≫ homDifferential A (mappingCone f) r s =
    (mappingCone (rightConeMap A f)).d r s ≫ rightConeTermHom A f s
  apply rightConeHom_ext f s
  · rintro ⟨p,q,hpq⟩
    have hq : q - 1 + 1 = q := by omega
    let E := rightConeTermHom A f r
    let a₀ := Pi.π (homFactors A (mappingCone f) r) ⟨p,q-1,by omega⟩
    let a₁ := Pi.π (homFactors A (mappingCone f) r) ⟨p+1,q,by omega⟩
    have hs := rightConeTermHom_fst A f s ⟨p,q,hpq⟩
    calc
      _ = -(E ≫ a₀ ≫ homMap (𝟙 _) ((fst f).1.v (q-1) q hq) ≫ homMap (𝟙 _) (B.d q (q+1))) +
          s.negOnePow • (E ≫ a₁ ≫ homMap (𝟙 _) ((fst f).1.v q (q+1) rfl) ≫
            homMap (A.d p (p+1)) (𝟙 _)) := by
        dsimp only [E,a₀,a₁]
        simp only [Category.assoc, homDifferential_component_assoc A (mappingCone f) r s h p q
          (q-1) hpq (by omega), add_comp, Linear.units_smul_comp, comp_add, Linear.comp_units_smul,
          homMap_comp, Category.id_comp, Category.comp_id, d_fst_v' f q (q+1) rfl,
          homMap_neg_right, comp_neg]
      _ = _ := by
        dsimp only [E,a₀,a₁]
        have h₀' := rightConeTermHom_fst'_assoc A f r ⟨p,q-1,by omega⟩ q hq
          (homMap (𝟙 (A.X p)) (B.d q (q+1)))
        have h₁' := rightConeTermHom_fst_assoc A f r ⟨p+1,q,by omega⟩
          (homMap (A.d p (p+1)) (𝟙 (B.X (q+1))))
        rw [h₀', h₁', Category.assoc, hs]
        simp only [d_fst_v_assoc (rightConeMap A f) r s (s+1) h rfl, neg_comp, Category.assoc,
          homDifferential_component A B s (s+1) rfl p (q+1) q
            (by omega) (by omega), comp_add, Linear.comp_units_smul, neg_add,
          Int.negOnePow_succ s, intUnits_neg_smul, neg_neg, comp_neg]
        dsimp only [s]
  · rintro ⟨p,q,hpq⟩
    have hq : q - 1 + 1 = q := by omega
    let E := rightConeTermHom A f r
    let a₀ := Pi.π (homFactors A (mappingCone f) r) ⟨p,q-1,by omega⟩
    let a₁ := Pi.π (homFactors A (mappingCone f) r) ⟨p+1,q,by omega⟩
    have hs := rightConeTermHom_snd A f s ⟨p,q,hpq⟩
    calc
      _ = (E ≫ a₀ ≫ homMap (𝟙 _) ((fst f).1.v (q-1) q hq) ≫ homMap (𝟙 _) (f.f q)) +
          (E ≫ a₀ ≫ homMap (𝟙 _) ((snd f).v (q-1) (q-1) (add_zero _)) ≫
            homMap (𝟙 _) (C.d (q-1) q)) +
          s.negOnePow • (E ≫ a₁ ≫ homMap (𝟙 _) ((snd f).v q q (add_zero _)) ≫
            homMap (A.d p (p+1)) (𝟙 _)) := by
        dsimp only [E,a₀,a₁]
        simp only [Category.assoc, homDifferential_component_assoc A (mappingCone f) r s h p q
          (q-1) hpq (by omega), add_comp, Linear.units_smul_comp, comp_add, Linear.comp_units_smul,
          homMap_comp, Category.id_comp, Category.comp_id, d_snd_v' f q, homMap_add_right]
      _ = _ := by
        dsimp only [E,a₀,a₁]
        have h₀ := rightConeTermHom_fst'_assoc A f r ⟨p,q-1,by omega⟩ q hq
          (homMap (𝟙 (A.X p)) (f.f q))
        have h₁ := rightConeTermHom_snd_assoc A f r ⟨p,q-1,by omega⟩
          (homMap (𝟙 (A.X p)) (C.d (q-1) q))
        have h₂ := rightConeTermHom_snd_assoc A f r ⟨p+1,q,by omega⟩
          (homMap (A.d p (p+1)) (𝟙 (C.X q)))
        rw [h₀, h₁, h₂, Category.assoc, hs]
        simp only [d_snd_v_assoc (rightConeMap A f) r s h, Category.assoc, signedHomMap_f_π,
          HomologicalComplex.id_f, add_comp, comp_add, Linear.comp_units_smul,
          homDifferential_component A C r s h p q (q-1) hpq (by omega)]
        dsimp only [s]
        abel

private abbrev leftConeMap {A B : Complex X} (f : A ⟶ B) (C : Complex X) :=
  signedHomMap f (𝟙 C)

private def leftConeTermHom {A B : Complex X} (f : A ⟶ B) (C : Complex X)
    (r j : ℤ) (hj : j + 1 = r) :
    homTerm (mappingCone f) C r ⟶ (mappingCone (leftConeMap f C)).X j :=
  (Pi.lift fun t : Triplet r =>
    Pi.π (homFactors (mappingCone f) C r) t ≫ homMap ((inr f).f t.p) (𝟙 _)) ≫
      (inl (leftConeMap f C)).v r j (by omega) +
  (Pi.lift fun t : Triplet j =>
    (r+1).negOnePow • (Pi.π (homFactors (mappingCone f) C r)
      ⟨t.p-1,t.q,by have := t.hpq; omega⟩ ≫
        homMap ((inl f).v t.p (t.p-1) (by omega)) (𝟙 _))) ≫
      (inr (leftConeMap f C)).f j

@[reassoc] private lemma leftConeTermHom_fst {A B : Complex X} (f : A ⟶ B) (C : Complex X)
    (r j : ℤ) (hj : j + 1 = r) (t : Triplet r) :
    leftConeTermHom f C r j hj ≫ (fst (leftConeMap f C)).1.v j r hj ≫
        Pi.π (homFactors B C r) t =
      Pi.π (homFactors (mappingCone f) C r) t ≫ homMap ((inr f).f t.p) (𝟙 _) := by
  simp only [leftConeTermHom, add_comp, Category.assoc, inl_v_fst_v_assoc, inr_f_fst_v_assoc,
    zero_comp, comp_zero, add_zero, Pi.lift_comp_π]

@[reassoc] private lemma leftConeTermHom_snd {A B : Complex X} (f : A ⟶ B) (C : Complex X)
    (r j : ℤ) (hj : j + 1 = r) (t : Triplet j) :
    leftConeTermHom f C r j hj ≫ (snd (leftConeMap f C)).v j j (add_zero _) ≫
        Pi.π (homFactors A C j) t =
      (r+1).negOnePow • (Pi.π (homFactors (mappingCone f) C r)
        ⟨t.p-1,t.q,by have := t.hpq; omega⟩ ≫
          homMap ((inl f).v t.p (t.p-1) (by omega)) (𝟙 _)) := by
  simp only [leftConeTermHom, add_comp, Category.assoc, inl_v_snd_v_assoc, inr_f_snd_v_assoc,
    zero_comp, comp_zero, zero_add, Pi.lift_comp_π]

@[reassoc] private lemma leftConeTermHom_snd' {A B : Complex X} (f : A ⟶ B) (C : Complex X)
    (r j : ℤ) (hj : j + 1 = r) (t : Triplet j) (p₀ : ℤ) (hp₀ : t.p - 1 = p₀) :
    leftConeTermHom f C r j hj ≫ (snd (leftConeMap f C)).v j j (add_zero _) ≫
        Pi.π (homFactors A C j) t =
      (r+1).negOnePow • (Pi.π (homFactors (mappingCone f) C r)
        ⟨p₀,t.q,by have := t.hpq; omega⟩ ≫ homMap ((inl f).v t.p p₀ (by omega)) (𝟙 _)) := by
  subst p₀
  exact leftConeTermHom_snd f C r j hj t

private def leftConeTermInv {A B : Complex X} (f : A ⟶ B) (C : Complex X)
    (r j : ℤ) (hj : j + 1 = r) :
    (mappingCone (leftConeMap f C)).X j ⟶ homTerm (mappingCone f) C r :=
  Pi.lift fun t =>
    (fst (leftConeMap f C)).1.v j r hj ≫
      Pi.π (homFactors B C r) t ≫ homMap ((snd f).v t.p t.p (add_zero _)) (𝟙 _) +
    (r+1).negOnePow • ((snd (leftConeMap f C)).v j j (add_zero _) ≫
      Pi.π (homFactors A C j) ⟨t.p+1,t.q,by have := t.hpq; omega⟩ ≫
        homMap ((fst f).1.v t.p (t.p+1) rfl) (𝟙 _))

@[reassoc] private lemma leftConeTermInv_inr {A B : Complex X} (f : A ⟶ B) (C : Complex X)
    (r j : ℤ) (hj : j + 1 = r) (t : Triplet r) :
    leftConeTermInv f C r j hj ≫ Pi.π (homFactors (mappingCone f) C r) t ≫
        homMap ((inr f).f t.p) (𝟙 _) =
      (fst (leftConeMap f C)).1.v j r hj ≫ Pi.π (homFactors B C r) t := by
  rw [← Category.assoc, leftConeTermInv, Pi.lift_comp_π]
  simp only [add_comp, Linear.units_smul_comp, Category.assoc, homMap_comp, Category.comp_id,
    inr_f_snd_v, inr_f_fst_v, homMap_id, homMap_zero_left, comp_zero, smul_zero, add_zero]

@[reassoc] private lemma leftConeTermInv_π {A B : Complex X} (f : A ⟶ B) (C : Complex X)
    (r j : ℤ) (hj : j + 1 = r) (t : Triplet r) (p₁ : ℤ) (hp₁ : t.p + 1 = p₁) :
    leftConeTermInv f C r j hj ≫ Pi.π (homFactors (mappingCone f) C r) t =
      (fst (leftConeMap f C)).1.v j r hj ≫
        Pi.π (homFactors B C r) t ≫ homMap ((snd f).v t.p t.p (add_zero _)) (𝟙 _) +
      (r+1).negOnePow • ((snd (leftConeMap f C)).v j j (add_zero _) ≫
        Pi.π (homFactors A C j) ⟨p₁,t.q,by have := t.hpq; omega⟩ ≫
          homMap ((fst f).1.v t.p p₁ hp₁) (𝟙 _)) := by
  subst p₁
  exact Pi.lift_comp_π _ _

@[reassoc] private lemma leftConeTermInv_inl {A B : Complex X} (f : A ⟶ B) (C : Complex X)
    (r j : ℤ) (hj : j + 1 = r) (t : Triplet j) (p₀ : ℤ) (hp₀ : t.p - 1 = p₀) :
    leftConeTermInv f C r j hj ≫
      Pi.π (homFactors (mappingCone f) C r) ⟨p₀,t.q,by have := t.hpq; omega⟩ ≫
        homMap ((inl f).v t.p p₀ (by omega)) (𝟙 _) =
      (r+1).negOnePow • ((snd (leftConeMap f C)).v j j (add_zero _) ≫ Pi.π (homFactors A C j) t) := by
  rcases t with ⟨p,q,hq⟩
  have hp : p₀+1=p := by change p-1=p₀ at hp₀; omega
  rw [leftConeTermInv_π_assoc f C r j hj ⟨p₀,q,by omega⟩ p hp]
  simp only [add_comp, Linear.units_smul_comp, Category.assoc, homMap_comp, Category.comp_id,
    inl_v_snd_v, inl_v_fst_v, homMap_id, homMap_zero_left, comp_zero, zero_add]

private lemma leftConeHom_ext {A B C : Complex X} (f : A ⟶ B) (r j : ℤ) (hj : j + 1 = r)
    {T : X.Modules} {l k : T ⟶ homTerm (mappingCone f) C r}
    (h₁ : ∀ t : Triplet r,
      l ≫ Pi.π (homFactors (mappingCone f) C r) t ≫ homMap ((inr f).f t.p) (𝟙 _) =
        k ≫ Pi.π (homFactors (mappingCone f) C r) t ≫ homMap ((inr f).f t.p) (𝟙 _))
    (h₂ : ∀ (t : Triplet j) (p₀ : ℤ) (_ : t.p - 1 = p₀),
      l ≫ Pi.π (homFactors (mappingCone f) C r) ⟨p₀,t.q,by have := t.hpq; omega⟩ ≫
          homMap ((inl f).v t.p p₀ (by omega)) (𝟙 _) =
        k ≫ Pi.π (homFactors (mappingCone f) C r) ⟨p₀,t.q,by have := t.hpq; omega⟩ ≫
          homMap ((inl f).v t.p p₀ (by omega)) (𝟙 _)) :
    l = k := by
  apply Pi.hom_ext
  rintro ⟨p,q,hq⟩
  have h :
      homMap ((inl f).v (p+1) p (by omega)) (𝟙 (C.X q)) ≫
          homMap ((fst f).1.v p (p+1) rfl) (𝟙 _) +
        homMap ((inr f).f p) (𝟙 (C.X q)) ≫
          homMap ((snd f).v p p (add_zero _)) (𝟙 _) = 𝟙 _ := by
    simp only [homMap_comp, Category.comp_id, ← homMap_add_left, cone_degree_id, homMap_id]
  have hh := h₂ ⟨p+1,q,by omega⟩ p (show p+1-1=p by omega)
  rw [← Category.comp_id (l ≫ Pi.π _ _), ← Category.comp_id (k ≫ Pi.π _ _), ← h]
  simp only [Category.assoc, comp_add]
  exact congrArg₂ (· + ·)
    (by simpa only [Category.assoc] using
      congrArg (· ≫ homMap ((fst f).1.v p (p+1) rfl) (𝟙 (C.X q))) hh)
    (by simpa only [Category.assoc] using
      congrArg (· ≫ homMap ((snd f).v p p (add_zero _)) (𝟙 (C.X q))) (h₁ ⟨p,q,hq⟩))

private def leftConeTermIso {A B : Complex X} (f : A ⟶ B) (C : Complex X)
    (r j : ℤ) (hj : j + 1 = r) :
    homTerm (mappingCone f) C r ≅ (mappingCone (leftConeMap f C)).X j where
  hom := leftConeTermHom f C r j hj
  inv := leftConeTermInv f C r j hj
  hom_inv_id := by
    apply leftConeHom_ext f r j hj
    · intro t
      simp only [Category.assoc, leftConeTermInv_inr, leftConeTermHom_fst, Category.id_comp]
    · intro t p₀ hp₀
      subst p₀
      simp only [Category.assoc, leftConeTermInv_inl f C r j hj t (t.p-1) rfl,
        Linear.comp_units_smul, leftConeTermHom_snd, smul_smul, Int.units_mul_self, one_smul,
        Category.id_comp]
  inv_hom_id := by
    apply ext_to (leftConeMap f C) j r hj
    · apply Pi.hom_ext
      intro t
      simp only [Category.assoc, leftConeTermHom_fst, leftConeTermInv_inr, Category.id_comp]
    · apply Pi.hom_ext
      intro t
      simp only [Category.assoc, leftConeTermHom_snd, Linear.comp_units_smul,
        leftConeTermInv_inl f C r j hj t (t.p-1) rfl, smul_smul, Int.units_mul_self, one_smul, Category.id_comp]

private lemma leftCone_comm {A B : Complex X} (f : A ⟶ B) (C : Complex X)
    (r j s k : ℤ) (hj : j + 1 = r) (hk : k + 1 = s) (hrs : r+1=s) :
    leftConeTermHom f C r j hj ≫ ((-1 : ℤ).negOnePow • (mappingCone (leftConeMap f C)).d j k) =
      homDifferential (mappingCone f) C r s ≫ leftConeTermHom f C s k hk := by
  have hkr : k = r := by omega
  subst k
  subst s
  apply ext_to (leftConeMap f C) r (r+1) rfl
  · apply Pi.hom_ext
    rintro ⟨p,q,hpq⟩
    simp only [Category.assoc, Linear.comp_units_smul, Linear.units_smul_comp,
      show (-1 : ℤ).negOnePow = -1 by decide, intUnits_neg_smul, one_smul,
      d_fst_v_assoc (leftConeMap f C) j r (r+1) hj rfl, neg_comp, comp_neg, neg_neg, leftConeTermHom_fst_assoc,
      leftConeTermHom_fst, homDifferential_component_assoc (mappingCone f) C r (r+1) rfl
        p q (q-1) hpq (by omega), homDifferential_component B C r (r+1) rfl p q (q-1) hpq
        (by omega), comp_add, add_comp, homMap_comp, Category.id_comp, Category.comp_id,
      inr_f_d]
  · apply Pi.hom_ext
    rintro ⟨p,q,hpq⟩
    simp only [Category.assoc, Linear.comp_units_smul, Linear.units_smul_comp,
      show (-1 : ℤ).negOnePow = -1 by decide, intUnits_neg_smul, one_smul,
      d_snd_v_assoc (leftConeMap f C) j r hj, add_comp, comp_add, leftConeTermHom_snd,
      leftConeTermHom_snd'_assoc f C r j hj ⟨p+1,q,by omega⟩ p (show p+1-1=p by omega),
      leftConeTermHom_snd_assoc, leftConeTermHom_fst_assoc, signedHomMap_f_π, HomologicalComplex.id_f,
      homDifferential_component A C j r hj p q (q-1) hpq (by omega),
      homDifferential_components_assoc (mappingCone f) C r (r+1) rfl (p-1) q (q-1) p
        (by omega) (by omega) (by omega), inl_v_d f p (p-1) (p+1) (by omega) (by omega),
      homMap_comp, Category.id_comp, Category.comp_id, sub_eq_add_neg, homMap_add_left,
      homMap_neg_left, comp_neg, neg_comp, smul_add, smul_smul]
    simp only [Int.negOnePow_succ, intUnits_neg_smul, neg_add, neg_neg, neg_mul, mul_neg,
      Int.units_mul_self, one_smul]
    abel

/-- A cone in the source is sent to the shifted cone of the reversed morphism. -/
def signedHomLeftConeIso {A B : Complex X} (f : A ⟶ B) (C : Complex X) :
    signedHomComplex (mappingCone f) C ≅ (mappingCone (leftConeMap f C))⟦(-1 : ℤ)⟧ :=
  HomologicalComplex.Hom.isoOfComponents (fun r => leftConeTermIso f C r (r + -1) (by omega))
    (fun r s h => leftCone_comm f C r (r + -1) s (s + -1) (by omega) (by omega)
      (by simpa [ComplexShape.up] using h))

end Cones


/-- The cochain model together with its projection, functoriality and locality laws. -/
def signedModel : SignedModel internalHomMaps.{u} where
  total := signedHomFunctor
  degreeIso _ _ _ := Iso.refl _
  differential A B r s h p q hpq := by
    dsimp only [signedHomFunctor, Iso.refl_hom, internalHomMaps]
    simp only [Category.id_comp]
    exact signedHomComplex_d_π A B r s h p q (p+r) hpq rfl
  map_degree f g r t := by
    dsimp only [signedHomFunctor, Iso.refl_hom, internalHomMaps]
    simp only [Category.id_comp]
    exact signedHomMap_f_π f g r t
  boundedBelow := signedHomBoundedBelow
  homotopy hf hg := ⟨signedHomHomotopy hf hg⟩
  restrictIso := restrictSignedHomNatIso
  sectionIso := signedHomSectionsIso
  section_naturality := signedHomSections_naturality
  section_component U A B r t x := by
    obtain ⟨v, hv, he⟩ := signedHomSections_component U A B r t x
    refine ⟨v, ?_, he⟩
    change ((𝟙 (homTerm A B r)) ≫ Pi.π (homFactors A B r) t).app U x =
      (homToSheaf (A.X t.p) (B.X t.q)).app (op U) v
    rw [Category.id_comp]
    exact hv

private lemma signedModel_π (A B : Complex X) {r : ℤ} (t : Triplet r) :
    signedModel.π A B t = Pi.π (homFactors A B r) t := Category.id_comp _

/-- The two cochain shift comparisons with their respective signs. -/
def signedHomShiftComparisons : ShiftComparisons signedModel.{u} where
  right := signedHomRightShiftIso
  right_component A B a r t := by
    change (rightShiftTermIso A B a r).hom ≫ signedModel.π A (B⟦a⟧) t =
      𝟙 (homTerm A B (r+a)) ≫ signedModel.π A B ⟨t.p,t.q+a,by have := t.hpq; omega⟩ ≫
        homMap (𝟙 _) (𝟙 _)
    rw [signedModel_π, signedModel_π, homMap_id, Category.comp_id, Category.id_comp]
    exact rightShiftTermIso_π A B a r t
  left := signedHomLeftShiftIso
  left_component A B a r t := by
    change (leftShiftTermIso A B a r).hom ≫ signedModel.π (A⟦a⟧) B t =
      (a * r + a * (a - 1) / 2).negOnePow •
        (𝟙 (homTerm A B (r + -a)) ≫ signedModel.π A B ⟨t.p+a,t.q,by have := t.hpq; omega⟩ ≫
          homMap (𝟙 _) (𝟙 _))
    rw [signedModel_π, signedModel_π, homMap_id, Category.comp_id, Category.id_comp]
    exact leftShiftTermIso_π A B a r t

/-- The unit comparison on the common signed model. -/
def signedHomUnitComparison : UnitComparison signedModel.{u} where
  iso := signedHomUnitIso
  component B r U x := by
    obtain ⟨v, hv, he⟩ := signedHomUnit_component B r U x
    refine ⟨v, ?_, he⟩
    rw [signedModel_π]
    exact hv

/-- The graded structural maps of the two cone comparisons. -/
def signedHomConeComparisons : ConeComparisons signedModel.{u} where
  right := signedHomRightConeIso
  right_fst A B C f r t := by
    rw [signedModel_π, signedModel_π]
    exact rightConeTermHom_fst A f r t
  right_snd A B C f r t := by
    rw [signedModel_π, signedModel_π]
    exact rightConeTermHom_snd A f r t
  left := signedHomLeftConeIso
  left_fst f C r t := by
    simp only [signedModel_π]
    exact leftConeTermHom_snd f C r (r - 1) (by omega) t
  left_snd f C r t := by
    simp only [signedModel_π]
    exact leftConeTermHom_fst f C r (r - 1) (by omega) t

theorem construction : constructionType.{u} :=
  ⟨⟨internalHomMaps, signedModel, signedHomShiftComparisons, signedHomConeComparisons,
    signedHomUnitComparison⟩⟩

end SchemeFoundations.DerivedSheafHom.Cochains
