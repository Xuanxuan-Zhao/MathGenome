import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHom

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CochainComplex.HomComplex
open Specs.SchemeFoundations.DerivedSheafHom
open SchemeFoundations.LineBundleSpecs (HomOn homToSheaf internalHom)

universe u

namespace Specs.SchemeFoundations.ClosedImmersionDerivedHomSections

attribute [local instance] HasDerivedCategory.standard

abbrev push {Z X : Scheme.{u}} (i : Z ⟶ X) := Scheme.Modules.pushforward i

abbrev pushComplex {Z X : Scheme.{u}} (i : Z ⟶ X) :=
  (push i).mapHomologicalComplex (.up ℤ)

abbrev rightComplex {Z X : Scheme.{u}} (R : X.Modules ⥤ Z.Modules) [R.Additive] :=
  R.mapHomologicalComplex (.up ℤ)

abbrev pushBounded {Z X : Scheme.{u}} (i : Z ⟶ X) (B : BoundedComplex Z) :
    BoundedComplex X := ⟨(pushComplex i).obj B.obj, by
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := B.property
  exact ⟨⟨l, inferInstance⟩, ⟨r, inferInstance⟩⟩⟩

abbrev rightInjective {Z X : Scheme.{u}} (R : X.Modules ⥤ Z.Modules) [R.Additive]
    (I : InjectiveComplex X) (h : injectivePlus Z ((rightComplex R).obj I.obj)) :
    InjectiveComplex Z := ⟨_, h⟩

abbrev injectiveQIso {X : Scheme.{u}} (I : InjectiveComplex X) :
    DerivedCategory.Plus.ι.obj ((injectiveQ X).obj I) ≅ DerivedCategory.Q.obj I.obj :=
  (DerivedCategory.Plus.QCompιIso X.Modules).app ⟨I.obj, I.property.1⟩

abbrev rHomModel {H : InternalMaps.{u}} {S : SignedModel H} (D : DerivedModel H S)
    {X : Scheme.{u}} (B : BoundedComplex X) (I : InjectiveComplex X) :=
  (D.rHom X).obj (op ((boundedQ X).obj B), (injectiveQ X).obj I)

abbrev topSections (X : Scheme.{u}) := underlyingSections (⊤ : X.Opens)

abbrev homModel {H : InternalMaps.{u}} (S : SignedModel H) {X : Scheme.{u}}
    (B : BoundedComplex X) (I : InjectiveComplex X) := totalObj S B.obj I.obj

abbrev projection {H : InternalMaps.{u}} (S : SignedModel H) {X : Scheme.{u}}
    (A B : Complex X) {r : ℤ} (t : Triplet r) :=
  (S.degreeIso A B r).hom ≫ Pi.π _ t

/-- The counit on the degreewise right-adjoint complex. -/
def complexCounit {Z X : Scheme.{u}} {i : Z ⟶ X} {R : X.Modules ⥤ Z.Modules}
    [R.Additive] (adj : push i ⊣ R) (K : Complex X) :
    (pushComplex i).obj ((rightComplex R).obj K) ⟶ K :=
  ((Functor.mapHomologicalComplexCompIso (Iso.refl (R ⋙ push i)) (.up ℤ)).hom.app K)
    ≫ (adj.counit.mapHomologicalComplex (.up ℤ)).app K ≫
    (Functor.mapHomologicalComplexIdIso X.Modules (.up ℤ)).hom.app K

/-- Restriction followed by its identification of shifts on the top open. -/
def topRestrict {X : Scheme.{u}} {G M : DC X} (r : ℤ) (f : G ⟶ M⟦r⟧) :
    (onOpenDerived (⊤ : X.Opens)).obj G ⟶ ((onOpenDerived (⊤ : X.Opens)).obj M)⟦r⟧ :=
  (onOpenDerived (⊤ : X.Opens)).map f ≫
    ((onOpenDerived (⊤ : X.Opens)).commShiftIso r).hom.app M

/-- The termwise isomorphism sends a local map to its counit factorization
on every smaller open. -/
def CounitOnSections {Z X : Scheme.{u}} {i : Z ⟶ X} {R : X.Modules ⥤ Z.Modules}
    (adj : push i ⊣ R)
    (e : ∀ (M : Z.Modules) (N : X.Modules),
      internalHom ((push i).obj M) N ≅ (push i).obj (internalHom M (R.obj N))) : Prop :=
  ∀ (M : Z.Modules) (N : X.Modules) (U : X.Opens)
    (v : HomOn ((push i).obj M) N U),
    ∃ w : HomOn M (R.obj N) (i ⁻¹ᵁ U),
      (e M N).hom.app U ((homToSheaf _ _).app (op U) v) =
        (homToSheaf _ _).app (op (i ⁻¹ᵁ U)) w ∧
      ∀ (V : Over U) (t : Γ(M, i ⁻¹ᵁ V.left)),
        (adj.counit.app N).app V.left
          (w.val.apply (Over.mk ((Opens.map i.base).map V.hom)) t) = v.val.apply V t

set_option maxHeartbeats 1000000 in
/-- The section comparison on the signed injective model is the derived
transpose, expressed in the direction of the shifted counit. -/
def comparesType : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) (R : X.Modules ⥤ Z.Modules) [R.Additive]
    [PreservesFiniteLimits (push i)] [PreservesFiniteColimits (push i)]
    (adj : push i ⊣ R)
    {H : InternalMaps.{u}} {S : SignedModel H} {D : DerivedModel H S}
    (C : SectionsComparison D)
    (I : InjectiveComplex X) (hJ : injectivePlus Z ((rightComplex R).obj I.obj))
    (B : BoundedComplex Z) (r : ℤ)
    (e : ∀ (M : Z.Modules) (N : X.Modules),
      internalHom ((push i).obj M) N ≅ (push i).obj (internalHom M (R.obj N))),
    CounitOnSections adj e →
    let J := rightInjective R I hJ
    let A := pushBounded i B
    let KX := homModel S A I
    let KZ := homModel S B J
    ∀ (c : KX ≅ (pushComplex i).obj KZ),
    (∀ (s : ℤ) (t : Triplet s),
      c.hom.f s ≫ (push i).map (projection S B.obj J.obj t) =
        projection S A.obj I.obj t ≫ (e (B.obj.X t.p) (I.obj.X t.q)).hom) →
    ∀ (g : (topSections X).obj ((pushComplex i).obj KZ) ≅ (topSections Z).obj KZ),
    (∀ n x, g.hom.f n x = (KZ.X n).presheaf.map
      (eqToHom (show (⊤ : Z.Opens) = i ⁻¹ᵁ (⊤ : X.Opens) by simp)).op x) →
    ∀ (h : AddCommGrpCat.of ((hypercohomology (⊤ : X.Opens) r).obj (rHomModel D A I)) ≅
        AddCommGrpCat.of ((hypercohomology (⊤ : Z.Opens) r).obj (rHomModel D B J))),
    (∀ x : ((moduleSections (⊤ : X.Opens)).obj KX).homology r,
      let eX := (((moduleSections (⊤ : X.Opens)).obj KX).sc r).mapHomologyIso
        (forget₂ _ AddCommGrpCat)
      let eZ := (((moduleSections (⊤ : Z.Opens)).obj KZ).sc r).mapHomologyIso
        (forget₂ _ AddCommGrpCat)
      let m := (topSections X).map c.hom ≫ g.hom
      h.hom (modelSectionMap D ⊤ A I r x) =
        modelSectionMap D ⊤ B J r (eZ.hom (HomologicalComplex.homologyMap m r (eX.inv x)))) →
    ∀ (x : (hypercohomology (⊤ : X.Opens) r).obj (rHomModel D A I))
      (v : DerivedCategory.Q.obj B.obj ⟶ (DerivedCategory.Q.obj J.obj)⟦r⟧),
    C.comparison ⊤ ((boundedQ Z).obj B) ((injectiveQ Z).obj J) r (h.hom x) =
      topRestrict r (v ≫ (shiftFunctor _ r).map (injectiveQIso J).inv) →
    C.comparison ⊤ ((boundedQ X).obj A) ((injectiveQ X).obj I) r x =
      topRestrict r (
        (push i).mapDerivedCategoryFactors.inv.app B.obj ≫
        (push i).mapDerivedCategory.map v ≫
        ((push i).mapDerivedCategory.commShiftIso r).hom.app (DerivedCategory.Q.obj J.obj) ≫
        (shiftFunctor _ r).map ((push i).mapDerivedCategoryFactors.hom.app J.obj ≫
          DerivedCategory.Q.map (complexCounit adj I.obj) ≫ (injectiveQIso I).inv))

end Specs.SchemeFoundations.ClosedImmersionDerivedHomSections
