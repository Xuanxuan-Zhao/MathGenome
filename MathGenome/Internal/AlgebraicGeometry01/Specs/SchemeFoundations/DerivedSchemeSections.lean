import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Abelian.RightDerived
import MathGenome.Internal.AdvancedHomologicalAlgebra.Specs.AdvancedHomologicalAlgebra.DerivedSectionsComposition

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace
open Specs.AdvancedHomologicalAlgebra.ClassicalDerivedValues
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors

universe u

namespace SchemeFoundations.DerivedSchemeSections

attribute [local instance] HasDerivedCategory.standard

/-- Sections of all structure-sheaf modules, with their action by the section ring. -/
def sections {X : Scheme.{u}} (U : X.Opens) :
    X.Modules ⥤ ModuleCat.{u} Γ(X, U) :=
  SheafOfModules.evaluation X.ringCatSheaf (op U)

instance {X : Scheme.{u}} (U : X.Opens) : PreservesFiniteLimits (sections U) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op U)))

instance {X : Scheme.{u}} (U : X.Opens) : (sections U).Additive := by
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts (sections U)
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- The restriction of scalars from sections to the ring of an affine base. -/
def baseScalars {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) (U : X.Opens) :
    ModuleCat.{u} Γ(X, U) ⥤ ModuleCat.{u} A :=
  ModuleCat.restrictScalars
    ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ U le_top).hom

instance {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) (U : X.Opens) :
    PreservesFiniteLimits (baseScalars p U) := by
  unfold baseScalars
  infer_instance

instance {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) (U : X.Opens) :
    PreservesFiniteColimits (baseScalars p U) := by
  unfold baseScalars
  infer_instance

instance {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) (U : X.Opens) :
    (baseScalars p U).Additive := by
  unfold baseScalars
  infer_instance

/-- The actual terminal-open evaluation of the restricted scheme, written
over the canonically identified section ring of the ambient open. -/
def openSections {X : Scheme.{u}} (U : X.Opens) :
    U.toScheme.Modules ⥤ ModuleCat.{u} Γ(X, U) :=
  sections (⊤ : U.toScheme.Opens) ⋙ ModuleCat.restrictScalars U.topIso.inv.hom

instance {X : Scheme.{u}} (U : X.Opens) : (openSections U).Additive := by
  unfold openSections
  infer_instance

/-- Restriction of scalars along the actual map of section rings of a morphism. -/
def inverseImageScalars {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    ModuleCat.{u} Γ(X, f ⁻¹ᵁ U) ⥤ ModuleCat.{u} Γ(Y, U) :=
  ModuleCat.restrictScalars (f.app U).hom

instance {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    PreservesFiniteLimits (inverseImageScalars f U) := by
  unfold inverseImageScalars
  infer_instance

instance {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    PreservesFiniteColimits (inverseImageScalars f U) := by
  unfold inverseImageScalars
  infer_instance

instance {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    (inverseImageScalars f U).Additive := by
  unfold inverseImageScalars
  infer_instance

/-- The evaluation map for an inclusion of opens, with its scalars restricted. -/
def sectionsRestriction {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) :
    sections U ⟶ sections V ⋙ ModuleCat.restrictScalars (X.presheaf.map (homOfLE h).op).hom where
  app M := M.val.map (homOfLE h).op
  naturality _ _ φ := (PresheafOfModules.Hom.naturality φ.val (homOfLE h).op).symm

/-- Sheafification on the opens site with the original ring sheaf. -/
def sheafify (X : Scheme.{u}) : X.PresheafOfModules ⥤ X.Modules :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

instance (X : Scheme.{u}) : (Scheme.Modules.toPresheafOfModules X).Additive where
  map_add := by intros; rfl

/-- Local cohomology of the inverse images of opens, formed on a single
cochain model. Its restriction maps are the presheaf cohomology maps. -/
def localCohomologyPresheaf {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : CochainComplex X.Modules ℤ) (q : ℕ) : Y.PresheafOfModules :=
  (((Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y)
    |>.mapHomologicalComplex (.up ℤ)).obj I).homology (q : ℤ)

end SchemeFoundations.DerivedSchemeSections

namespace Specs.SchemeFoundations.DerivedSchemeSections

open _root_.SchemeFoundations.DerivedSchemeSections
attribute [local instance] HasDerivedCategory.standard

def cohomologyType := ∀ {X : Scheme.{u}} (U : X.Opens) (q : ℕ),
  X.Modules ⥤ ModuleCat.{u} Γ(X, U)

def cohomologyValue : cohomologyType.{u} := fun U q => (sections U).rightDerived q

def baseCohomologyType := ∀ {A : CommRingCat.{u}} {X : Scheme.{u}}
  (p : X ⟶ Spec A) (U : X.Opens) (q : ℕ), X.Modules ⥤ ModuleCat.{u} A

def baseCohomologyValue : baseCohomologyType.{u} :=
  fun p U q => cohomologyValue U q ⋙ baseScalars p U

def higherDirectImageType := ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ), X.Modules ⥤ Y.Modules

def higherDirectImageValue : higherDirectImageType.{u} :=
  fun f q => (Scheme.Modules.pushforward f).rightDerived q

def derivedSectionsType := ∀ {X : Scheme.{u}} (U : X.Opens),
  DerivedCategory.Plus X.Modules ⥤ DerivedCategory.Plus (ModuleCat.{u} Γ(X, U))

def derivedSectionsValue : derivedSectionsType.{u} :=
  fun U => (sections U).rightDerivedFunctorPlus

def derivedPushforwardType := ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
  DerivedCategory.Plus X.Modules ⥤ DerivedCategory.Plus Y.Modules

def derivedPushforwardValue : derivedPushforwardType.{u} :=
  fun f => (Scheme.Modules.pushforward f).rightDerivedFunctorPlus

def derivedBaseSectionsType := ∀ {A : CommRingCat.{u}} {X : Scheme.{u}}
  (p : X ⟶ Spec A) (U : X.Opens),
  DerivedCategory.Plus X.Modules ⥤ DerivedCategory.Plus (ModuleCat.{u} A)

def derivedBaseSectionsValue : derivedBaseSectionsType.{u} := fun p U =>
  (sections U ⋙ baseScalars p U).rightDerivedFunctorPlus

/-- The bounded-below model computes the same functor, including its morphisms. -/
def comparisonType : Prop :=
  (∀ {X : Scheme.{u}} (U : X.Opens) (q : ℕ),
    Nonempty (rightValue (sections U) q ≅ cohomologyValue U q)) ∧
  (∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ),
    Nonempty (rightValue (Scheme.Modules.pushforward f) q ≅ higherDirectImageValue f q)) ∧
  (∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) (U : X.Opens) (q : ℕ),
    Nonempty (rightValue (sections U ⋙ baseScalars p U) q ≅ baseCohomologyValue p U q))

def degreeZeroType : Prop :=
  (∀ {X : Scheme.{u}} (U : X.Opens),
    ∃ e : cohomologyValue U 0 ≅ sections U, e.inv = (sections U).toRightDerivedZero) ∧
  (∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    ∃ e : higherDirectImageValue f 0 ≅ Scheme.Modules.pushforward f,
      e.inv = (Scheme.Modules.pushforward f).toRightDerivedZero)

def longExactType : Prop :=
  (∀ {X : Scheme.{u}} (U : X.Opens), IsCohomological (rightSystem (sections U))) ∧
  (∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    IsCohomological (rightSystem (Scheme.Modules.pushforward f))) ∧
  (∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) (U : X.Opens),
    IsCohomological (rightSystem (sections U ⋙ baseScalars p U)))

/-- Transport the actual connecting morphisms across the canonical
comparisons between models of right derived functors. -/
def transportSystem {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (S : CohomologicalSystem C D) (V : ℕ → C ⥤ D) (e : ∀ q, S.value q ≅ V q) :
    CohomologicalSystem C D where
  value := V
  δ h q := (e q).inv.app _ ≫ S.δ h q ≫ (e (q + 1)).hom.app _

def cohomologyLongExactType : Prop :=
  (∀ {X : Scheme.{u}} (U : X.Opens),
    ∃ e : ∀ q, rightValue (sections U) q ≅ cohomologyValue U q,
      IsCohomological (transportSystem (rightSystem (sections U)) (cohomologyValue U) e)) ∧
  (∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    ∃ e : ∀ q, rightValue (Scheme.Modules.pushforward f) q ≅ higherDirectImageValue f q,
      IsCohomological (transportSystem (rightSystem (Scheme.Modules.pushforward f))
        (higherDirectImageValue f) e)) ∧
  (∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) (U : X.Opens),
    ∃ e : ∀ q, rightValue (sections U ⋙ baseScalars p U) q ≅ baseCohomologyValue p U q,
      IsCohomological (transportSystem (rightSystem (sections U ⋙ baseScalars p U))
        (baseCohomologyValue p U) e))

/-- Restriction is exact, preserves injectives, and computes the same
cohomology on the actual open subscheme. -/
def openComparisonType : Prop :=
  ∀ {X : Scheme.{u}} (U : X.Opens),
    let J := Scheme.Modules.restrictFunctor U.ι
    PreservesFiniteLimits J ∧ PreservesFiniteColimits J ∧
    (∀ M : X.Modules, Injective M → Injective (J.obj M)) ∧
    Nonempty (J ⋙ openSections U ≅ sections U) ∧
    ∀ q : ℕ, Nonempty (cohomologyValue U q ≅ J ⋙ (openSections U).rightDerived q)

section ExactPostcomposition

variable {C D E : Type*} [Category* C] [Abelian C] [HasInjectiveResolutions C]
  [Category* D] [Abelian D] [Category* E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (T : D ⥤ E) [T.Additive]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- Exact scalar restriction commutes with cohomology on the resolution complex. -/
def homotopyHomologyComparison (q : ℕ) :
    T.mapHomotopyCategory (.up ℕ) ⋙ HomotopyCategory.homologyFunctor E (.up ℕ) q ≅
      HomotopyCategory.homologyFunctor D (.up ℕ) q ⋙ T := by
  let c := ComplexShape.up ℕ
  let HD := HomotopyCategory.homologyFunctor D c q
  let HE := HomotopyCategory.homologyFunctor E c q
  let CD := HomologicalComplex.homologyFunctor D c q
  let CE := HomologicalComplex.homologyFunctor E c q
  let QD := HomotopyCategory.quotient D c
  let QE := HomotopyCategory.quotient E c
  let HT := T.mapHomotopyCategory c
  let CT := T.mapHomologicalComplex c
  let e : CT ⋙ CE ≅ CD ⋙ T :=
    NatIso.ofComponents (fun K => (K.sc q).mapHomologyIso T)
      (fun f => ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor D c q).map f) T)
  apply CategoryTheory.Quotient.natIsoLift
  calc
    QD ⋙ HT ⋙ HE ≅ (QD ⋙ HT) ⋙ HE := (Functor.associator _ _ _).symm
    _ ≅ (CT ⋙ QE) ⋙ HE := isoWhiskerRight (T.mapHomotopyCategoryFactors c).symm _
    _ ≅ CT ⋙ QE ⋙ HE := Functor.associator _ _ _
    _ ≅ CT ⋙ CE := isoWhiskerLeft _ (HomotopyCategory.homologyFunctorFactors E c q)
    _ ≅ CD ⋙ T := e
    _ ≅ (QD ⋙ HD) ⋙ T := isoWhiskerRight (HomotopyCategory.homologyFunctorFactors D c q).symm _
    _ ≅ QD ⋙ HD ⋙ T := Functor.associator _ _ _

/-- The exact postcomposition identification for ordinary right derived functors. -/
def rightDerivedPostcompose (q : ℕ) :
    (F ⋙ T).rightDerived q ≅ F.rightDerived q ⋙ T :=
  (Functor.associator _ _ _) ≪≫
    isoWhiskerLeft (injectiveResolutions C)
      (isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ T)) (.up ℕ)).symm _
        ≪≫ Functor.associator _ _ _ ≪≫
        isoWhiskerLeft _ (homotopyHomologyComparison T q)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm

end ExactPostcomposition

/-- Natural isomorphisms of functors induce isomorphisms of their derived functors. -/
def rightDerivedIso {C D : Type*} [Category* C] [Abelian C] [HasInjectiveResolutions C]
    [Category* D] [Abelian D] {F G : C ⥤ D} [F.Additive] [G.Additive]
    (e : F ≅ G) (q : ℕ) : F.rightDerived q ≅ G.rightDerived q where
  hom := e.hom.rightDerived q
  inv := e.inv.rightDerived q
  hom_inv_id := by rw [← NatTrans.rightDerived_comp, Iso.hom_inv_id, NatTrans.rightDerived_id]
  inv_hom_id := by rw [← NatTrans.rightDerived_comp, Iso.inv_hom_id, NatTrans.rightDerived_id]

def localCohomologyType :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ), X.Modules ⥤ Y.PresheafOfModules

/-- The presheaf-valued right derived functor of direct image before sheafification. -/
def localCohomologyValue : localCohomologyType.{u} :=
  fun {X Y} f q => (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y).rightDerived q

/-- Evaluation commutes with presheaf cohomology and retains the original
target section-ring action. -/
def localEvaluationType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (q : ℕ),
    Nonempty (localCohomologyValue f q ⋙ PresheafOfModules.evaluation Y.ringCatSheaf.obj (op U) ≅
      cohomologyValue (f ⁻¹ᵁ U) q ⋙ inverseImageScalars f U)

def localSheafificationType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ),
    Nonempty (localCohomologyValue f q ⋙ sheafify Y ≅ higherDirectImageValue f q)

/-- The derived restriction is induced by the termwise restriction of sections. -/
def restrictionType :=
  ∀ {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (q : ℕ),
    cohomologyValue U q ⟶
      cohomologyValue V q ⋙ ModuleCat.restrictScalars (X.presheaf.map (homOfLE h).op).hom

def restrictionValue : restrictionType.{u} := fun {X} {U V} h q =>
  (sectionsRestriction h).rightDerived q ≫
    (rightDerivedPostcompose (sections V)
      (ModuleCat.restrictScalars (X.presheaf.map (homOfLE h).op).hom) q).hom

def baseRestrictionType :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) {U V : X.Opens}
    (h : V ≤ U) (q : ℕ), baseCohomologyValue p U q ⟶ baseCohomologyValue p V q

/-- Open restriction with the unchanged action of the affine base ring. -/
def baseRestrictionValue : baseRestrictionType.{u} := fun {A X} p {U V} h q => by
  let T := ModuleCat.restrictScalars (X.presheaf.map (homOfLE h).op).hom
  have e : (((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ V le_top).hom) =
      (X.presheaf.map (homOfLE h).op).hom.comp
        (((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ U le_top).hom) := by
    rw [← CommRingCat.hom_comp, Category.assoc]
    exact congrArg (fun g : Γ(Spec A, ⊤) ⟶ Γ(X, V) => ((Scheme.ΓSpecIso A).inv ≫ g).hom)
      (p.appLE_map (U := ⊤) (V := U) (V' := V) le_top (homOfLE h).op).symm
  let t : T ⋙ baseScalars p U ≅ baseScalars p V :=
    (ModuleCat.restrictScalarsComp' _ _ _ e).symm
  exact whiskerRight (restrictionValue h q) (baseScalars p U) ≫
    (Functor.associator _ _ _).hom ≫ whiskerLeft _ t.hom

/-- Any nonnegative injective resolution computes the derived functor, in
every degree, with the original coefficients. -/
def resolutionComputationType : Prop :=
  ∀ {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]
    (M : C) (I : CochainComplex C ℤ) [I.IsStrictlyGE 0]
    (ι : (CochainComplex.singleFunctor C 0).obj M ⟶ I),
    QuasiIso ι → (∀ k, Injective (I.X k)) → ∀ q : ℕ,
    Nonempty ((F.rightDerived q).obj M ≅
      ((F.mapHomologicalComplex (.up ℤ)).obj I).homology (q : ℤ))

def flasqueAcyclicType : Prop :=
  ∀ {X : Scheme.{u}} (M : X.Modules),
    AdvancedHomologicalAlgebra.SheafTheory.IsFlasque X.ringCatSheaf M →
    ∀ (U : X.Opens) (n : ℕ), IsZero ((cohomologyValue U (n + 1)).obj M)

def forgetCoefficientsType : Prop :=
  ∀ {X : Scheme.{u}} (U : X.Opens) (q : ℕ),
    Nonempty (cohomologyValue U q ⋙ forget₂ (ModuleCat.{u} Γ(X, U)) AddCommGrpCat.{u} ≅
      SheafOfModules.toSheaf X.ringCatSheaf ⋙
        (AdvancedHomologicalAlgebra.SheafTheory.abelianSections X.toTopCat U).rightDerived q)

def pushforwardAcyclicType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.Modules), Injective I →
    ∀ (U : Y.Opens) (n : ℕ),
      IsZero ((cohomologyValue U (n + 1)).obj ((Scheme.Modules.pushforward f).obj I))

/-- Every injective resolution computes the local presheaf and its sheafification. -/
def localDescriptionType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)
    (I : CochainComplex X.Modules ℤ) [I.IsStrictlyGE 0]
    (ι : (CochainComplex.singleFunctor X.Modules 0).obj M ⟶ I),
    QuasiIso ι → (∀ k, Injective (I.X k)) → ∀ q : ℕ,
    (∀ U : Y.Opens, Nonempty ((localCohomologyPresheaf f I q).obj (op U) ≅
      (inverseImageScalars f U).obj ((cohomologyValue (f ⁻¹ᵁ U) q).obj M))) ∧
    Nonempty ((higherDirectImageValue f q).obj M ≅ (sheafify Y).obj (localCohomologyPresheaf f I q))

/-- The normalized composition on all of D⁺ using the actual structure map.
The pinned specification records its termwise map on injective models. -/
def compositionType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    Nonempty (AdvancedHomologicalAlgebra.DerivedSectionsTheory.SectionsDerivedData
      X.ringCatSheaf Y.ringCatSheaf f.base f.toRingCatSheafHom)

/-- The derived composition comparison on each target open. -/
def compositionOnOpenType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens),
    Nonempty (derivedPushforwardValue f ⋙ derivedSectionsValue U ≅
      derivedSectionsValue (f ⁻¹ᵁ U) ⋙ (inverseImageScalars f U).rightDerivedFunctorPlus)

section UnitOnStalk

variable {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- The bounded-below localization of a single complex. -/
def stalkComplex (C : Type*) [Category* C] [Abelian C] :
    C ⥤ CochainComplex.Plus C :=
  (CochainComplex.plus C).lift (CochainComplex.singleFunctor C 0)
    (fun M => ⟨0, inferInstance⟩)

def stalkLocalization (C : Type*) [Category* C] [Abelian C] :
    DerivedCategory.Plus.singleFunctor C 0 ≅ stalkComplex C ⋙ DerivedCategory.Plus.Q :=
  ((Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).whiskeringRight C).preimageIso
    (DerivedCategory.singleFunctorIsoCompQ C 0)

def mappedStalk (F : C ⥤ D) [F.Additive] :
    F ⋙ stalkComplex D ≅ stalkComplex C ⋙ F.mapCochainComplexPlus :=
  ((Functor.FullyFaithful.ofFullyFaithful (CochainComplex.Plus.ι D)).whiskeringRight C).preimageIso
    (F.mapCochainComplexSingleFunctor 0).symm

/-- The map from the underived value, in degree zero, to its derived image. -/
def unitOnStalk :
    F ⋙ DerivedCategory.Plus.singleFunctor D 0 ⟶
      DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus :=
  (isoWhiskerLeft F (stalkLocalization D)).hom ≫
    (Functor.associator _ _ _).inv ≫ whiskerRight (mappedStalk F).hom _ ≫
    (Functor.associator _ _ _).hom ≫ whiskerLeft _ F.rightDerivedFunctorPlusUnit ≫
    (Functor.associator _ _ _).inv ≫ whiskerRight (stalkLocalization C).inv _

end UnitOnStalk

/-- Derived sections applied to the ordinary pullback adjunction unit, followed
by the comparison from the underived pushforward to the derived pushforward. -/
def pullbackComparisonType :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    DerivedCategory.Plus.singleFunctor Y.Modules 0 ⋙ derivedSectionsValue (⊤ : Y.Opens) ⟶
      ((Scheme.Modules.pullback f ⋙ DerivedCategory.Plus.singleFunctor X.Modules 0) ⋙
        derivedPushforwardValue f) ⋙ derivedSectionsValue (⊤ : Y.Opens)

def pullbackComparisonValue : pullbackComparisonType.{u} := fun f =>
  whiskerRight
    (whiskerRight (Scheme.Modules.pullbackPushforwardAdjunction f).unit _ ≫
      (Functor.associator _ _ _).hom ≫
      whiskerLeft _ (unitOnStalk (Scheme.Modules.pushforward f)) ≫
      (Functor.associator _ _ _).inv) _

end Specs.SchemeFoundations.DerivedSchemeSections
