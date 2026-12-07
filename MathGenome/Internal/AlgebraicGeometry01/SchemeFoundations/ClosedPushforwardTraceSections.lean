import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClosedPushforwardTraceSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.GroupHochschildSerre
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

namespace SchemeFoundations.ClosedPushforwardTraceSections

open Specs.SchemeFoundations.ClosedPushforwardTraceSections
open AdvancedHomologicalAlgebra.GroupHochschildSerre
open AdvancedHomologicalAlgebra.AcyclicTermComparison (rightComparison rightVanishing)
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)
open AdvancedHomologicalAlgebra.GrothendieckEdges (stalkToDerived degreeZeroUnit)
open Specs.SchemeFoundations.DerivedSchemeSections (rightDerivedPostcompose)
open SchemeFoundations.DerivedSchemeSections (sections baseScalars pushforwardAcyclic)

open private cochainPlusCompIso exactDerivedPlusFactors_hom_app_map
  exactDerivedPlusStalkIso_hom_map from
  MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.GroupHochschildSerre

open private complex_model_comparison from
  MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.TotalRightDerivedFunctor

universe u

attribute [local instance] HasDerivedCategory.standard
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

variable {X Y : Scheme.{u}} {A : CommRingCat.{u}}

/-- Pushforward of a sheaf viewed as a single complex is the single complex
of its pushforward. -/
def exactPushStalk : exactPushStalkType.{u} := exactPushStalkValue

section Exact
variable (i : X ⟶ Y) [PreservesFiniteColimits (Scheme.Modules.pushforward i)] (p : Y ⟶ Spec A)

local notation "P" => Scheme.Modules.pushforward i
local notation "G" => globalSections p
local notation "H" => globalSections (i ≫ p)
local notation "RG" => CategoryTheory.Functor.rightDerivedFunctorPlus (globalSections p)
local notation "RH" => CategoryTheory.Functor.rightDerivedFunctorPlus (globalSections (i ≫ p))

private theorem exactPushStalk_eq :
    exactPushStalk i = exactDerivedPlusStalkIso P := by
  apply Iso.ext
  apply NatTrans.ext
  funext E
  apply DerivedCategory.Plus.ι.map_injective
  simp only [exactPushStalk, exactPushStalkValue, FullyFaithful.preimageIso_hom,
    FullyFaithful.whiskeringRight_preimage_app, FullyFaithful.map_preimage]
  exact (exactDerivedPlusStalkIso_hom_map P E).symm

private theorem pushModelIso_eq (I : CochainComplex.Plus X.Modules) :
    pushModelIso i I = (exactDerivedPlusFactors P).app I := by
  apply Iso.ext
  apply DerivedCategory.Plus.ι.map_injective
  rw [pushModelIso, Functor.preimageIso_hom, Functor.map_preimage]
  exact (exactDerivedPlusFactors_hom_app_map P I).symm

/-- This is the inverse orientation of the sections comparison, induced by
the underived sections identity and exact derived precomposition. -/
private def comparison : RH ⟶ exactDerivedPlus P ⋙ RG :=
  (sectionsCompIso i p).inv.rightDerivedFunctorPlus ≫ derivedPrecomposition P G

private instance : (comparison i p).CommShift ℤ := by
  change ((sectionsCompIso i p).inv.rightDerivedFunctorPlus ≫
    derivedPrecomposition P G).CommShift ℤ
  infer_instance

private theorem comparison_onComplex (I : CochainComplex.Plus X.Modules) :
    (H).rightDerivedFunctorPlusUnit.app I ≫
        (comparison i p).app (DerivedCategory.Plus.Q.obj I) =
      DerivedCategory.Plus.Q.map ((sectionsCompIso i p).inv.mapCochainComplexPlus.app I) ≫
        (G).rightDerivedFunctorPlusUnit.app ((P).mapCochainComplexPlus.obj I) ≫
        (RG).map (pushModelIso i I).inv := by
  simp only [comparison, NatTrans.comp_app, ← Category.assoc]
  rw [NatTrans.rightDerivedFunctorPlus_fac_app, Category.assoc, derivedPrecomposition_unit,
    cochainPlusCompIso_inv_app, CategoryTheory.Functor.map_id, Category.id_comp, pushModelIso_eq]
  simp only [Category.assoc]
  rfl

omit [PreservesFiniteColimits P] in
private theorem pushedInjective_acyclic (J : X.Modules) (hJ : Injective J) :
    ∀ q : ℕ, IsZero (((G).rightDerived (q + 1)).obj ((P).obj J)) := by
  intro q
  let S := sections (⊤ : Y.Opens)
  let T := baseScalars p ⊤
  exact (T.map_isZero (pushforwardAcyclic i J hJ ⊤ q)).of_iso
    ((rightDerivedPostcompose S T (q + 1)).app ((P).obj J))

private theorem comparison_isIso : IsIso (comparison i p) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro L
  obtain ⟨a, K, hK, hb, ⟨e⟩⟩ :=
    AdvancedHomologicalAlgebra.InjectiveComplexReplacement.plusRepresentative X.Modules L
  let I : CochainComplex.Plus X.Modules := ⟨K, a, hb⟩
  let e' : L ≅ DerivedCategory.Plus.Q.obj I := DerivedCategory.Plus.ι.preimageIso e
  apply (NatTrans.isIso_app_iff_of_iso (comparison i p) e').mpr
  letI : IsIso ((H).rightDerivedFunctorPlusUnit.app I) :=
    complex_model_comparison H I hK
  letI : IsIso ((G).rightDerivedFunctorPlusUnit.app ((P).mapCochainComplexPlus.obj I)) := by
    rw [Functor.rightDerivedFunctorPlusUnit_app]
    let J := (HomotopyCategory.Plus.quotient Y.Modules).obj ((P).mapCochainComplexPlus.obj I)
    letI : IsIso ((G).rightDerivedFunctorPlusUnith.app J) :=
      rightComparison Y.Modules (ModuleCat.{u} A) G J (fun n =>
        (rightVanishing _ _ G _).mpr fun q =>
          (pushedInjective_acyclic i p _ (hK n) q).of_iso
            ((natRightDerivedIso G (q + 1)).app _))
    infer_instance
  let eS : (H).mapCochainComplexPlus ≅ (P ⋙ G).mapCochainComplexPlus :=
    { hom := (sectionsCompIso i p).inv.mapCochainComplexPlus
      inv := (sectionsCompIso i p).hom.mapCochainComplexPlus
      hom_inv_id := by
        rw [← NatTrans.mapCochainComplexPlus_comp, Iso.inv_hom_id, NatTrans.mapCochainComplexPlus_id]
      inv_hom_id := by
        rw [← NatTrans.mapCochainComplexPlus_comp, Iso.hom_inv_id, NatTrans.mapCochainComplexPlus_id] }
  haveI : IsIso ((sectionsCompIso i p).inv.mapCochainComplexPlus.app I) :=
    (eS.app I).isIso_hom
  rw [← isIso_comp_left_iff ((H).rightDerivedFunctorPlusUnit.app I), comparison_onComplex]
  infer_instance

/-- The normalized comparison of derived sections after exact closed pushforward. -/
def sectionsPushIso : sectionsPushIsoType i p :=
  letI := comparison_isIso i p
  (asIso (comparison i p)).symm

instance : (sectionsPushIso i p).hom.CommShift ℤ := by
  letI := comparison_isIso i p
  change ((asIso (comparison i p)).inv).CommShift ℤ
  haveI : ((asIso (comparison i p)).hom).CommShift ℤ :=
    inferInstanceAs ((comparison i p).CommShift ℤ)
  exact NatTrans.CommShift.of_iso_inv (asIso (comparison i p)) ℤ

theorem sectionsPushIso_onComplex : OnComplex i p (sectionsPushIso i p) :=
  comparison_onComplex i p

/-- The termwise identity on bounded-below injective representatives
determines the natural comparison. -/
theorem sectionsPushIso_unique (e : sectionsPushIsoType i p)
    (he : ∀ I : CochainComplex.Plus X.Modules, (∀ n : ℤ, Injective (I.obj.X n)) →
      OnComplexAt i p e I) :
    e = sectionsPushIso i p := by
  have hInv : e.inv = (sectionsPushIso i p).inv := by
    apply NatTrans.ext
    funext L
    obtain ⟨a, K, hK, hb, ⟨s⟩⟩ :=
      AdvancedHomologicalAlgebra.InjectiveComplexReplacement.plusRepresentative X.Modules L
    let I : CochainComplex.Plus X.Modules := ⟨K, a, hb⟩
    let s' : L ≅ DerivedCategory.Plus.Q.obj I := DerivedCategory.Plus.ι.preimageIso s
    letI : IsIso ((H).rightDerivedFunctorPlusUnit.app I) :=
      complex_model_comparison H I hK
    have hI : e.inv.app (DerivedCategory.Plus.Q.obj I) =
        (sectionsPushIso i p).inv.app (DerivedCategory.Plus.Q.obj I) :=
      (cancel_epi ((H).rightDerivedFunctorPlusUnit.app I)).mp
        ((he I hK).trans (sectionsPushIso_onComplex i p I).symm)
    let R := exactPush i ⋙ derivedGlobalSections p
    apply (Iso.cancel_iso_hom_right _ _ (R.mapIso s')).mp
    change _ ≫ R.map s'.hom = _ ≫ R.map s'.hom
    rw [← e.inv.naturality s'.hom, ← (sectionsPushIso i p).inv.naturality s'.hom, hI]
  have hSymm : e.symm = (sectionsPushIso i p).symm := Iso.ext hInv
  exact congrArg Iso.symm hSymm

/-- The comparison intertwines every shifted morphism from a sheaf,
using the same identification of the pushed single complex. -/
theorem sectionsPushIso_shiftedMap : ShiftedMapFormula i p (sectionsPushIso i p) := by
  intro E L a f
  let R := exactPush i ⋙ derivedGlobalSections p
  let S := derivedGlobalSections (i ≫ p)
  let e := sectionsPushIso i p
  have h : R.map f ≫ (R.commShiftIso a).hom.app L ≫ (e.hom.app L)⟦a⟧' =
      e.hom.app _ ≫ S.map f ≫ (S.commShiftIso a).hom.app L := by
    rw [NatTrans.shift_app_comm e.hom a L, NatTrans.naturality_assoc]
  simpa only [R, S, e, ShiftedHom.map, Functor.map_comp, Category.assoc, sectionsStalkIso,
    Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.comp_map,
    Functor.commShiftIso_comp_hom_app]
    using congrArg (fun g => (derivedGlobalSections p).map ((exactPushStalkValue i).inv.app E) ≫ g) h

private theorem comparison_stalkToDerived (E : X.Modules) :
    (stalkToDerived H).app E ≫ (comparison i p).app
        ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj E) ≫
        (RG).map ((exactPushStalk i).hom.app E) =
      (DerivedCategory.Plus.singleFunctor (ModuleCat.{u} A) 0).map
        ((sectionsCompIso i p).inv.app E) ≫ (stalkToDerived G).app ((P).obj E) := by
  simp only [comparison, NatTrans.comp_app, ← Category.assoc]
  rw [stalkToDerived_natural, Category.assoc, Category.assoc, exactPushStalk_eq]
  rw [derivedPrecomposition_stalkToDerived]

/-- On degree-zero cohomology the comparison is the ordinary sections map. -/
theorem sectionsPushIso_degreeZero (E : X.Modules) :
    globalSectionClass p ((P).obj E) ≫ (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) 0).map
      (sectionsStalkIso i p (sectionsPushIso i p) E).hom =
    (sectionsCompIso i p).hom.app E ≫ globalSectionClass (i ≫ p) E := by
  let H₀ := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) 0
  let S := DerivedCategory.Plus.singleFunctor (ModuleCat.{u} A) 0
  let ε := DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0
  let e := sectionsStalkIso i p (sectionsPushIso i p) E
  let t := (sectionsCompIso i p).app E
  have h := H₀.congr_map (comparison_stalkToDerived i p E)
  simp only [Functor.map_comp] at h
  have hε := ε.inv.naturality t.inv
  change t.inv ≫ ε.inv.app _ = ε.inv.app _ ≫ H₀.map (S.map t.inv) at hε
  have he : globalSectionClass (i ≫ p) E ≫ H₀.map e.inv =
      t.inv ≫ globalSectionClass p ((P).obj E) := by
    simp only [globalSectionClass, degreeZeroUnit, NatTrans.comp_app, isoWhiskerLeft_inv,
      whiskerLeft_app, whiskerRight_app, Category.assoc]
    change ε.inv.app _ ≫ H₀.map ((stalkToDerived H).app E) ≫ H₀.map e.inv =
      t.inv ≫ ε.inv.app _ ≫ H₀.map ((stalkToDerived G).app ((P).obj E))
    have hEinv : e.inv = (comparison i p).app
        ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj E) ≫
        (RG).map ((exactPushStalk i).hom.app E) := rfl
    rw [hEinv, Functor.map_comp, ← Category.assoc (t.inv), hε]
    simp only [Category.assoc, h]
    rfl
  change globalSectionClass p ((P).obj E) ≫ H₀.map e.hom =
    t.hom ≫ globalSectionClass (i ≫ p) E
  apply (cancel_epi t.inv).mp
  rw [← Category.assoc t.inv, ← he, Category.assoc, ← H₀.map_comp, e.inv_hom_id]
  erw [H₀.map_id, Category.comp_id]

/-- The class represented by the section 1 is the same on both schemes. -/
theorem sectionsPushIso_unit :
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) 0).map
        (sectionsStalkIso i p (sectionsPushIso i p) (structureModule X)).hom
        (globalSectionClass p _ (pushedUnitSection i p)) =
      globalSectionClass (i ≫ p) _ (unitSection (i ≫ p)) :=
  congrArg (fun f => ModuleCat.Hom.hom f (pushedUnitSection i p))
    (sectionsPushIso_degreeZero i p (structureModule X))

end Exact

private theorem sheafIsZeroOfEmpty [IsEmpty X] (E : X.Modules) : IsZero E := by
  apply (IsZero.iff_id_eq_zero E).mpr
  ext U x
  have h : (1 : Γ(X, U)) = 0 := Subsingleton.elim _ _
  change x = 0
  calc
    x = (1 : Γ(X, U)) • x := (one_smul _ x).symm
    _ = 0 := by rw [h, zero_smul]

/-- Every bounded-below derived module on the empty scheme is zero. -/
theorem derivedIsZeroOfEmpty [IsEmpty X] (L : DerivedCategory.Plus X.Modules) :
    IsZero L := by
  obtain ⟨a, K, _, hb, ⟨e⟩⟩ :=
    AdvancedHomologicalAlgebra.InjectiveComplexReplacement.plusRepresentative X.Modules L
  let I : CochainComplex.Plus X.Modules := ⟨K, a, hb⟩
  have hI : IsZero I := by
    apply (IsZero.iff_id_eq_zero I).mpr
    apply (CochainComplex.Plus.ι X.Modules).map_injective
    apply HomologicalComplex.hom_ext
    intro n
    exact (sheafIsZeroOfEmpty (K.X n)).eq_of_src _ _
  let e' : L ≅ DerivedCategory.Plus.Q.obj I := DerivedCategory.Plus.ι.preimageIso e
  exact (DerivedCategory.Plus.Q.map_isZero hI).of_iso e'

theorem closedSections : closedSectionsType.{u} := by
  intro X Y A i p _ _
  letI := (SchemeFoundations.CoherentModules.closed_pushforward_exact i).2
  refine ⟨inferInstance, sectionsPushIso i p, sectionsPushIso_onComplex i p,
    sectionsPushIso_unique i p, inferInstance,
    sectionsPushIso_shiftedMap i p, sectionsPushIso_degreeZero i p, sectionsPushIso_unit i p, ?_⟩
  intro h L
  letI := h
  have z : IsZero ((derivedGlobalSections (i ≫ p)).obj L) :=
    (globalSections (i ≫ p)).rightDerivedFunctorPlus.map_isZero (derivedIsZeroOfEmpty L)
  exact ⟨z.of_iso ((sectionsPushIso i p).app L), z⟩

end SchemeFoundations.ClosedPushforwardTraceSections
