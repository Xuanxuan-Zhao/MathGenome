import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HigherImageBaseChangeMap
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SeparatedCohomologyLocalization
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback

open AlgebraicGeometry CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison (SchemeOverRing)
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange (CohomologyBaseChange)
open Specs.SchemeFoundations.HigherImageBaseChangeMap (Model UnitModel)
open Specs.SchemeFoundations.DerivedSchemeSections (stalkComplex mappedStalk)
open AdvancedHomologicalAlgebra.CechToCohomology
  (natResolutionPlus natResolutionPlusι mapExtendIso mapExtendIso_hom_f)

universe u
noncomputable section

namespace Specs.SchemeFoundations.FlatAffineCochainBaseChange

attribute [local instance] HasDerivedCategory.standard

/-- The ordinary injective resolution extended to a bounded-below integer cochain model. -/
def modelOfInjectiveResolution.{uc, vc} {C : Type uc} [Category.{vc} C] [Abelian C]
    {M : C} (I : InjectiveResolution M) : Model M where
  complex := natResolutionPlus I
  augmentation := natResolutionPlusι I
  quasiIso := inferInstanceAs (QuasiIso I.ι')
  injective n := inferInstanceAs (Injective (I.cochainComplex.X n))

/-- Extend the specified cochain lift by zero in negative degrees. -/
def extendResolutionMap.{uc, ud, vc, vd} {C : Type uc} {D : Type ud}
    [Category.{vc} C] [Abelian C] [Category.{vd} D] [Abelian D]
    (F : D ⥤ C) [F.Additive] {I : CochainComplex C ℕ} {J : CochainComplex D ℕ}
    (l : I ⟶ (F.mapHomologicalComplex (.up ℕ)).obj J) :
    I.extend ComplexShape.embeddingUpNat ⟶
      (F.mapHomologicalComplex (.up ℤ)).obj (J.extend ComplexShape.embeddingUpNat) :=
  extendMap l ComplexShape.embeddingUpNat ≫ (mapExtendIso F J ComplexShape.embeddingUpNat).inv

/-- Components of the extended lift in the original degrees. -/
def extendResolutionMap_f_type : Prop :=
  ∀ {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (F : D ⥤ C) [F.Additive] {I : CochainComplex C ℕ} {J : CochainComplex D ℕ}
    (l : I ⟶ (F.mapHomologicalComplex (.up ℕ)).obj J) (n : ℕ),
  (extendResolutionMap F l).f (n : ℤ) =
      (I.extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom ≫ l.f n ≫
        F.map (J.extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv

/-- Applying a functor and a comparison of functors commutes with extension of the lift. -/
def extendResolutionMap_naturality_type : Prop :=
  ∀ {C D E : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [Category* D] [Abelian D] [Category* E] [Abelian E]
    (P : D ⥤ C) (F : C ⥤ E) (G : D ⥤ E) [P.Additive] [F.Additive] [G.Additive]
    (t : P ⋙ F ⟶ G) {I : CochainComplex C ℕ} {J : CochainComplex D ℕ}
    (l : I ⟶ (P.mapHomologicalComplex (.up ℕ)).obj J),
  ((F.mapHomologicalComplex (.up ℤ)).map (extendResolutionMap P l) ≫
        (t.mapHomologicalComplex (.up ℤ)).app (J.extend ComplexShape.embeddingUpNat)) ≫
        (mapExtendIso G J ComplexShape.embeddingUpNat).hom =
      (mapExtendIso F I ComplexShape.embeddingUpNat).hom ≫
        extendMap ((F.mapHomologicalComplex (.up ℕ)).map l ≫
          (t.mapHomologicalComplex (.up ℕ)).app J) ComplexShape.embeddingUpNat

set_option backward.isDefEq.respectTransparency false in
private theorem extendResolutionMap_f {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (F : D ⥤ C) [F.Additive] {I : CochainComplex C ℕ} {J : CochainComplex D ℕ}
    (l : I ⟶ (F.mapHomologicalComplex (.up ℕ)).obj J) (n : ℕ) :
    (extendResolutionMap F l).f (n : ℤ) =
      (I.extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).hom ≫ l.f n ≫
        F.map (J.extendXIso ComplexShape.embeddingUpNat (rfl : (n : ℤ) = n)).inv := by
  let e := ComplexShape.embeddingUpNat
  have hn : e.f n = (n : ℤ) := rfl
  let α := mapExtendIso F J e
  let β := ((F.mapHomologicalComplex (.up ℕ)).obj J).extendXIso e hn
  have hα : β.inv ≫ α.inv.f (n : ℤ) =
      F.map (J.extendXIso e hn).inv := by
    have h := mapExtendIso_hom_f F J e hn
    change α.hom.f (n : ℤ) ≫ β.hom = _ at h
    have hi : α.inv.f (n : ℤ) ≫ α.hom.f (n : ℤ) = 𝟙 _ :=
      congrArg (fun f => f.f (n : ℤ)) α.inv_hom_id
    have hi' : α.inv.f (n : ℤ) ≫ α.hom.f (n : ℤ) ≫ β.hom = β.hom := by
      rw [← assoc, hi, id_comp]
    apply (cancel_mono (F.map (J.extendXIso e hn).hom)).mp
    calc
      _ = β.inv ≫ β.hom := by rw [assoc, ← h, hi']
      _ = _ := by
        rw [β.inv_hom_id, ← F.map_comp, Iso.inv_hom_id, F.map_id]
        rfl
  change (extendMap l e).f (n : ℤ) ≫ α.inv.f (n : ℤ) = _
  rw [extendMap_f l e hn, assoc, assoc, hα]

set_option backward.isDefEq.respectTransparency false in
/-- Use the extension of the specified strict lift as the bounded-below unit
roof. Its right leg is the identity because flat pushforward preserves injectives. -/
def flatUnitModelOfResolutionMap {X Y : Scheme.{u}} (a : Y ⟶ X) [Flat a] {M : X.Modules}
    (I : InjectiveResolution M) (J : InjectiveResolution ((Scheme.Modules.pullback a).obj M))
    (l : I.cocomplex ⟶ ((Scheme.Modules.pushforward a).mapHomologicalComplex (.up ℕ)).obj
      J.cocomplex)
    (hl : I.ι.f 0 ≫ l.f 0 = (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M ≫
      (Scheme.Modules.pushforward a).map (J.ι.f 0)) :
    UnitModel a M (modelOfInjectiveResolution I) (modelOfInjectiveResolution J) := by
  let P := Scheme.Modules.pushforward a
  let N := (Scheme.Modules.pullback a).obj M
  let η : M ⟶ P.obj N := (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M
  letI : P.PreservesInjectiveObjects :=
    LinearAlgebraicGroups.FlatCohomology.flatPushforwardPreservesInjectives a
  let k := extendResolutionMap P l
  refine ⟨P.mapCochainComplexPlus.obj (natResolutionPlus J),
    fun n => P.injective_obj_of_injective (inferInstanceAs (Injective (J.cochainComplex.X n))),
    𝟙 _, inferInstance, (CochainComplex.plus X.Modules).homMk k, ?_⟩
  apply congrArg DerivedCategory.Plus.Q.map
  simp only [comp_id]
  apply (CochainComplex.plus X.Modules).hom_ext
  have hs : ((mappedStalk P).hom.app N).hom =
      (singleMapHomologicalComplex P (.up ℤ) 0).inv.app N := by
    let F := (Functor.FullyFaithful.ofFullyFaithful
      (CochainComplex.Plus.ι X.Modules)).whiskeringRight Y.Modules
    exact congrArg (fun t => t.app N) (F.map_preimage
      (X := P ⋙ stalkComplex X.Modules)
      (Y := stalkComplex Y.Modules ⋙ P.mapCochainComplexPlus)
      (P.mapCochainComplexSingleFunctor 0).inv)
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  change I.ι' ≫ k = (CochainComplex.singleFunctor X.Modules 0).map η ≫
    ((mappedStalk P).hom.app N).hom ≫ (P.mapHomologicalComplex (.up ℤ)).map J.ι'
  rw [hs]
  change I.ι' ≫ k = (CochainComplex.singleFunctor X.Modules 0).map η ≫
    (singleMapHomologicalComplex P (.up ℤ) 0).inv.app N ≫
      (P.mapHomologicalComplex (.up ℤ)).map J.ι'
  apply from_single_hom_ext
  change I.ι'.f 0 ≫ k.f 0 =
    ((CochainComplex.singleFunctor X.Modules 0).map η).f 0 ≫
      ((singleMapHomologicalComplex P (.up ℤ) 0).inv.app N).f 0 ≫ P.map (J.ι'.f 0)
  change I.ι'.f 0 ≫ (extendResolutionMap P l).f 0 =
    ((HomologicalComplex.single X.Modules (.up ℤ) 0).map η).f 0 ≫
      ((singleMapHomologicalComplex P (.up ℤ) 0).inv.app N).f 0 ≫ P.map (J.ι'.f 0)
  have hk0 := extendResolutionMap_f P l 0
  change (extendResolutionMap P l).f 0 = _ at hk0
  rw [I.ι'_f_zero, J.ι'_f_zero, single_map_f_self, singleMapHomologicalComplex_inv_app_self, hk0]
  simp only [InjectiveResolution.cochainComplexXIso, assoc, Iso.inv_hom_id_assoc]
  rw [← P.map_comp]
  let x := (singleObjXSelf (.up ℤ) 0 M).hom
  let y := singleObjXSelf (.up ℤ) 0 N
  let z := (J.cochainComplexXIso 0 0 rfl).inv
  change x ≫ I.ι.f 0 ≫ l.f 0 ≫ P.map z = x ≫ η ≫ P.map (y.inv ≫ y.hom ≫ J.ι.f 0 ≫ z)
  rw [Iso.inv_hom_id_assoc, P.map_comp]
  simpa only [assoc] using congrArg (fun f => x ≫ f ≫ P.map z) hl

section

/-- The cohomology of an adjoint cochain map is the adjoint of the induced cohomology map. -/
def adjointHomologyMap_type : Prop :=
  ∀ {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {ι : Type*} {c : ComplexShape ι} {L : C ⥤ D} {R : D ⥤ C}
    [L.PreservesZeroMorphisms] [R.PreservesZeroMorphisms]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (adj : L ⊣ R) {K : HomologicalComplex C c} {J : HomologicalComplex D c}
    (k : K ⟶ (R.mapHomologicalComplex c).obj J) (n : ι),
  ((K.sc n).mapHomologyIso L).inv ≫ homologyMap
        ((L.mapHomologicalComplex c).map k ≫ (adj.counit.mapHomologicalComplex c).app J) n =
      (adj.homEquiv _ _).symm (homologyMap k n ≫ ((J.sc n).mapHomologyIso R).hom)

end

/-- Canonical affine-global cohomology base change under a flat map of base rings. -/
def flatBaseChangeType : Prop :=
  ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B), φ.Flat →
    ∀ (X : SchemeOverRing A) [QuasiCompact X.hom] [QuasiSeparated X.hom]
      (F : X.left.Modules), F.IsQuasicoherent → CohomologyBaseChange φ X F

def modelOfInjectiveResolution_type :=
  ∀ {C : Type*} [Category* C] [Abelian C]
    {M : C} (_ : InjectiveResolution M), Model M

def extendResolutionMap_type :=
  ∀ {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (F : D ⥤ C) [F.Additive] {I : CochainComplex C ℕ} {J : CochainComplex D ℕ}
    (_ : I ⟶ (F.mapHomologicalComplex (.up ℕ)).obj J),
    I.extend ComplexShape.embeddingUpNat ⟶
      (F.mapHomologicalComplex (.up ℤ)).obj (J.extend ComplexShape.embeddingUpNat)

def flatUnitModelOfResolutionMap_type :=
  ∀ {X Y : Scheme.{u}} (a : Y ⟶ X) [Flat a] {M : X.Modules}
    (I : InjectiveResolution M) (J : InjectiveResolution ((Scheme.Modules.pullback a).obj M))
    (l : I.cocomplex ⟶ ((Scheme.Modules.pushforward a).mapHomologicalComplex (.up ℕ)).obj
      J.cocomplex),
    I.ι.f 0 ≫ l.f 0 = (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M ≫
      (Scheme.Modules.pushforward a).map (J.ι.f 0) →
    UnitModel a M (modelOfInjectiveResolution I) (modelOfInjectiveResolution J)

end Specs.SchemeFoundations.FlatAffineCochainBaseChange
