import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HigherImageBaseChangeMap
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedBaseChangePasting
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OpenDirectImageMate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ResiduePointModuleComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RightDerivedHomologyEdgeCoherence
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.HigherDirectImageLocalDescription
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.LieHochschildSerre
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Category CategoryTheory.Functor
open CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

universe u

namespace SchemeFoundations.HigherImageBaseChangeMap

attribute [local instance] HasDerivedCategory.standard

/-- Base change on higher direct images, adjoint to restriction via the ordinary
pullback unit and the derived direct image comparisons. -/
def comparison : Specs.SchemeFoundations.HigherImageBaseChangeMap.comparisonType.{u} := comparisonValueOnSquare

section Naturality

variable {X X' S T : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S}
  {b : X' ⟶ T} {g : T ⟶ S} {M N : X.Modules}

@[reassoc]
lemma pullbackUnit_naturality (v : M ⟶ N) :
    (DerivedCategory.Plus.singleFunctor X.Modules 0).map v ≫ pullbackUnit a N =
      pullbackUnit a M ≫
        (derivedPushforwardValue a).map
          ((DerivedCategory.Plus.singleFunctor X'.Modules 0).map ((Scheme.Modules.pullback a).map v)) := by
  let S := DerivedCategory.Plus.singleFunctor X.Modules 0
  let η := (Scheme.Modules.pullbackPushforwardAdjunction a).unit
  let α := unitOnStalk (Scheme.Modules.pushforward a)
  change S.map v ≫ (S.map (η.app N) ≫ α.app _) =
    (S.map (η.app M) ≫ α.app _) ≫ _
  have hη := η.naturality v
  change v ≫ η.app N = η.app M ≫ _ at hη
  rw [← S.map_comp_assoc, hη, S.map_comp, assoc, assoc]
  exact congrArg (fun t => S.map (η.app M) ≫ t) (α.naturality _)

@[reassoc]
lemma derivedComparison_naturality (h : a ≫ f = b ≫ g) (v : M ⟶ N) :
    ((DerivedCategory.Plus.singleFunctor X.Modules 0) ⋙ derivedPushforwardValue f).map v ≫
        derivedComparison h N =
      derivedComparison h M ≫
        (derivedPushforwardValue g).map ((derivedPushforwardValue b).map
          ((DerivedCategory.Plus.singleFunctor X'.Modules 0).map ((Scheme.Modules.pullback a).map v))) := by
  unfold derivedComparison
  simp only [Functor.comp_map, assoc]
  rw [← map_comp_assoc, pullbackUnit_naturality, map_comp, assoc]
  erw [(composePushforward a f).inv.naturality_assoc,
    (pushforwardSquare h).hom.rightDerivedFunctorPlus.naturality_assoc,
    (composePushforward b g).hom.naturality]
  rfl

@[reassoc]
lemma unadjointed_naturality (h : a ≫ f = b ≫ g) (q : ℕ) (v : M ⟶ N) :
    (higherDirectImageValue f q).map v ≫ unadjointed h q N =
      unadjointed h q M ≫
        (Scheme.Modules.pushforward g).map ((higherDirectImageValue b q).map
          ((Scheme.Modules.pullback a).map v)) := by
  let H := DerivedCategory.Plus.homologyFunctor S.Modules (q : ℤ)
  let F := Scheme.Modules.pushforward f
  let G := Scheme.Modules.pushforward g
  let B := Scheme.Modules.pushforward b
  let v' := (Scheme.Modules.pullback a).map v
  let s := (DerivedCategory.Plus.singleFunctor X.Modules 0).map v
  let t := B.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor X'.Modules 0).map v')
  have hc := congrArg H.map (derivedComparison_naturality h v)
  change H.map (F.rightDerivedFunctorPlus.map s ≫ derivedComparison h N) =
    H.map (derivedComparison h M ≫ G.rightDerivedFunctorPlus.map t) at hc
  simp only [map_comp] at hc
  have he := (edge G (q : ℤ)).naturality t
  change H.map (G.rightDerivedFunctorPlus.map t) ≫ _ = _ ≫
    G.map ((DerivedCategory.Plus.homologyFunctor T.Modules (q : ℤ)).map t) at he
  have hn := congrArg G.map ((natRightDerivedIso B q).hom.naturality v')
  simp only [map_comp] at hn
  unfold unadjointed
  simp only [assoc]
  erw [(natRightDerivedIso F q).inv.naturality_assoc]
  change _ ≫ H.map (F.rightDerivedFunctorPlus.map s) ≫ H.map (derivedComparison h N) ≫ _ =
    _ ≫ H.map (derivedComparison h M) ≫ _
  rw [← assoc (H.map (F.rightDerivedFunctorPlus.map s)), hc, assoc]
  unfold derivedPushforwardValue higherDirectImageValue
  erw [← assoc (H.map (G.rightDerivedFunctorPlus.map t)), he, assoc, ← hn]
  simp only [assoc]
  rfl

/-- The comparison is natural in the coefficient sheaf. -/
@[reassoc]
theorem naturality (h : IsPullback a b f g) (q : ℕ) (v : M ⟶ N) :
    (Scheme.Modules.pullback g).map ((higherDirectImageValue f q).map v) ≫ comparison h q N =
      comparison h q M ≫ (higherDirectImageValue b q).map ((Scheme.Modules.pullback a).map v) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  simpa only [adj, comparison, comparisonValueOnSquare, Equiv.apply_symm_apply] using
    unadjointed_naturality h.w q v

end Naturality

section Models

/-- Every sheaf has an injective resolution usable by the cochain comparison. -/
theorem modelExists {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C] (M : C) :
    Nonempty (Model M) := by
  let K := (stalkComplex C).obj M
  haveI : K.obj.IsStrictlyGE 0 := inferInstanceAs
    (((CochainComplex.singleFunctor C 0).obj M).IsStrictlyGE 0)
  obtain ⟨L, _, r, hr⟩ := CochainComplex.Plus.exists_quasiIso_injective K 0
  exact ⟨⟨(InjectiveObject.ι C).mapCochainComplexPlus.obj L, r, hr,
    fun n => inferInstanceAs (Injective ((L.obj.X n).obj))⟩⟩

/-- A morphism into a bounded-below complex of injectives lifts to a cochain
map on any bounded-below cochain source. -/
lemma liftToInjectiveModel {C : Type*} [Category* C] [Abelian C]
    {I J : CochainComplex.Plus C} (hJ : ∀ n, Injective (J.obj.X n))
    (v : DerivedCategory.Plus.Q.obj I ⟶ DerivedCategory.Plus.Q.obj J) :
    ∃ w : I ⟶ J, DerivedCategory.Plus.Q.map w = v := by
  obtain ⟨n, hn⟩ := J.property
  letI := hn
  letI (n : ℤ) := hJ n
  have hK := CochainComplex.isKInjective_of_injective J.obj n
  let F := HomotopyCategory.Plus.quotient C
  let e := DerivedCategory.Plus.quotientCompQhIso C
  obtain ⟨w, hw⟩ := (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective
    (F.obj I) (F.obj J) hK).surjective (e.hom.app I ≫ v ≫ e.inv.app J)
  obtain ⟨w, rfl⟩ := F.map_surjective w
  refine ⟨w, ?_⟩
  rw [← cancel_mono (e.inv.app J), ← cancel_epi (e.hom.app I)]
  erw [← e.hom.naturality_assoc, hw]
  simp

/-- The unit roofs used to compare injective models exist for every pair of
injective models, including for a nonflat map. -/
theorem unitModelExists {X X' : Scheme.{u}} (a : X' ⟶ X) (M : X.Modules)
    (I : Model M) (J : Model ((Scheme.Modules.pullback a).obj M)) :
    Nonempty (UnitModel a M I J) := by
  let A := Scheme.Modules.pushforward a
  let K := A.mapCochainComplexPlus.obj J.complex
  obtain ⟨n, hn⟩ := K.property
  letI := hn
  obtain ⟨L, _, r, hr⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let L' := (InjectiveObject.ι X.Modules).mapCochainComplexPlus.obj L
  let m := (stalkComplex X.Modules).map ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M) ≫
          (mappedStalk A).hom.app _ ≫ A.mapCochainComplexPlus.map J.augmentation ≫ r
  haveI : IsIso (DerivedCategory.Plus.Q.map I.augmentation) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso X.Modules) _ I.quasiIso
  obtain ⟨w, hw⟩ := liftToInjectiveModel (I := I.complex) (J := L')
    (fun n => inferInstanceAs (Injective ((L.obj.X n).obj)))
    (inv (DerivedCategory.Plus.Q.map I.augmentation) ≫ DerivedCategory.Plus.Q.map m)
  refine ⟨⟨L', fun n => inferInstanceAs (Injective ((L.obj.X n).obj)), r, hr, w, ?_⟩⟩
  rw [Functor.map_comp, hw, IsIso.hom_inv_id_assoc]

end Models

section AcyclicModels

open AdvancedHomologicalAlgebra.LieHochschildSerre (composition_unit_on_complex)
open AdvancedHomologicalAlgebra.CechToCohomology (intUnit_isIso)

variable {X X' S : Scheme.{u}}

/-- The direct image of an injective model is acyclic term by term
for the next direct image. -/
lemma pushforwardUnitOnInjectiveImage (a : X' ⟶ X) (f : X ⟶ S)
    (I : CochainComplex.Plus X'.Modules) (hI : ∀ n, Injective (I.obj.X n)) :
    IsIso ((Scheme.Modules.pushforward f).rightDerivedFunctorPlusUnit.app
      ((Scheme.Modules.pushforward a).mapCochainComplexPlus.obj I)) := by
  let P := Scheme.Modules.pushforward a
  let F := Scheme.Modules.pushforward f
  haveI := intUnit_isIso (P ⋙ F) I hI
  haveI := intUnit_isIso P I hI
  haveI := compositionIsIso a f (DerivedCategory.Plus.Q.obj I)
  change IsIso (F.rightDerivedFunctorPlusUnit.app (P.mapCochainComplexPlus.obj I))
  apply (isIso_comp_right_iff _
    (F.rightDerivedFunctorPlus.map (P.rightDerivedFunctorPlusUnit.app I))).mp
  rw [← composition_unit_on_complex P F I]
  infer_instance

/-- After applying direct image, the replacement leg of the unit roof
still gives an isomorphism in the derived category. -/
lemma pushforwardOfUnitModelResolution (a : X' ⟶ X) (f : X ⟶ S) {M : X.Modules}
    {I : Model M} {J : Model ((Scheme.Modules.pullback a).obj M)} (L : UnitModel a M I J) :
    IsIso (DerivedCategory.Plus.Q.map
      ((Scheme.Modules.pushforward f).mapCochainComplexPlus.map L.resolution)) := by
  let F := Scheme.Modules.pushforward f
  haveI : IsIso (DerivedCategory.Plus.Q.map L.resolution) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso X.Modules) _ L.quasiIso
  haveI := intUnit_isIso F L.replacement L.injective
  haveI := pushforwardUnitOnInjectiveImage a f J.complex J.injective
  change IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map L.resolution))
  apply (isIso_comp_right_iff _ (F.rightDerivedFunctorPlusUnit.app L.replacement)).mp
  change IsIso ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map L.resolution ≫
    F.rightDerivedFunctorPlusUnit.app L.replacement)
  rw [F.rightDerivedFunctorPlusUnit.naturality]
  change IsIso (F.rightDerivedFunctorPlusUnit.app _ ≫
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map L.resolution))
  infer_instance

open SchemeFoundations.DerivedSchemeSections (sections)
open AdvancedHomologicalAlgebra.SheafTheory (IsFlasque)
open AdvancedHomologicalAlgebra.AcyclicTermComparison (rightComparison rightVanishing)
open AdvancedHomologicalAlgebra.FlasqueAcyclicity (flasqueAcyclic)
open AdvancedHomologicalAlgebra.HigherDirectImageLocalDescription
  (injectivePushforwardFlasque pushforwardFlasque)

/-- Taking sections of a bounded-below flasque complex computes its derived
sections, with the termwise section map as comparison. -/
lemma sectionUnitOnFlasque (U : S.Opens) (I : CochainComplex.Plus S.Modules)
    (hI : ∀ n, IsFlasque S.ringCatSheaf (I.obj.X n)) :
    IsIso ((sections U).rightDerivedFunctorPlusUnit.app I) := by
  let F := sections U
  let I' := (HomotopyCategory.Plus.quotient S.Modules).obj I
  haveI : IsIso (F.rightDerivedFunctorPlusUnith.app I') := by
    apply rightComparison S.Modules (ModuleCat.{u} Γ(S, U)) F I'
    intro n
    apply (rightVanishing S.Modules (ModuleCat.{u} Γ(S, U)) F (I.obj.X n)).mpr
    intro q
    let M := I.obj.X n
    let K := AdvancedHomologicalAlgebra.CechToCohomology.plusStalk M
    let e := (DerivedCategory.Plus.quotientCompQhIso S.Modules).app K
    exact (flasqueAcyclic S.ringCatSheaf U M (hI n) q).of_iso
      ((DerivedCategory.Plus.homologyFunctor _ ((q + 1 : ℕ) : ℤ)).mapIso
        (F.rightDerivedFunctorPlus.mapIso e))
  change IsIso (F.rightDerivedFunctorPlusUnit.app I)
  simp only [Functor.rightDerivedFunctorPlusUnit_app]
  infer_instance

/-- The replacement leg remains invertible after taking sections of the
direct image on any base open. -/
lemma sectionsOfUnitModelResolution (a : X' ⟶ X) (f : X ⟶ S) {M : X.Modules}
    {I : Model M} {J : Model ((Scheme.Modules.pullback a).obj M)} (L : UnitModel a M I J)
    (U : S.Opens) (q : ℕ) :
    IsIso ((modelCohomology (Scheme.Modules.pushforward f ⋙ sections U) q).map L.resolution.hom) := by
  let A := Scheme.Modules.pushforward a
  let F := Scheme.Modules.pushforward f
  let E := sections U
  let r := F.mapCochainComplexPlus.map L.resolution
  haveI : IsIso (DerivedCategory.Plus.Q.map r) := pushforwardOfUnitModelResolution a f L
  haveI := sectionUnitOnFlasque U (F.mapCochainComplexPlus.obj L.replacement) (fun n =>
    injectivePushforwardFlasque X.ringCatSheaf S.ringCatSheaf f.base f.toRingCatSheafHom _
      (L.injective n))
  haveI := sectionUnitOnFlasque U (F.mapCochainComplexPlus.obj (A.mapCochainComplexPlus.obj J.complex))
    (fun n => pushforwardFlasque X.ringCatSheaf S.ringCatSheaf f.base f.toRingCatSheafHom _
      (injectivePushforwardFlasque X'.ringCatSheaf X.ringCatSheaf a.base a.toRingCatSheafHom _
        (J.injective n)))
  haveI hQ : IsIso (DerivedCategory.Plus.Q.map (E.mapCochainComplexPlus.map r)) := by
    apply (isIso_comp_right_iff _ (E.rightDerivedFunctorPlusUnit.app _)).mp
    change IsIso ((E.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map r ≫
      E.rightDerivedFunctorPlusUnit.app _)
    rw [E.rightDerivedFunctorPlusUnit.naturality]
    change IsIso (E.rightDerivedFunctorPlusUnit.app _ ≫
      E.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map r))
    infer_instance
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(S, U)) (q : ℤ)
  have hn := (localizedHomology (ModuleCat.{u} Γ(S, U)) (q : ℤ)).hom.naturality
    (E.mapCochainComplexPlus.map r)
  haveI : IsIso (H.map (DerivedCategory.Plus.Q.map (E.mapCochainComplexPlus.map r))) := inferInstance
  change IsIso ((CochainComplex.Plus.ι _ ⋙ HomologicalComplex.homologyFunctor _ (.up ℤ) (q : ℤ)).map
    (E.mapCochainComplexPlus.map r))
  rw [← isIso_comp_left_iff ((localizedHomology (ModuleCat.{u} Γ(S, U)) (q : ℤ)).hom.app _),
    ← hn]
  change IsIso (H.map (DerivedCategory.Plus.Q.map (E.mapCochainComplexPlus.map r)) ≫ _)
  infer_instance

end AcyclicModels

section UnitNormalization

variable {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  [Category* D] [Abelian D] (A : C ⥤ D) [A.Additive]

/-- The underived-to-derived map on a module, computed on an augmented
cochain model. -/
lemma unitOnStalk_on_model {M : D} {N : C} (v : M ⟶ A.obj N) (J : Model N) :
    (DerivedCategory.Plus.singleFunctor D 0).map v ≫
      (unitOnStalk A).app N ≫
      A.rightDerivedFunctorPlus.map
        ((stalkLocalization C).hom.app N ≫ DerivedCategory.Plus.Q.map J.augmentation) =
    (stalkLocalization D).hom.app M ≫
      DerivedCategory.Plus.Q.map
        ((stalkComplex D).map v ≫ (mappedStalk A).hom.app N ≫
          A.mapCochainComplexPlus.map J.augmentation) ≫
      A.rightDerivedFunctorPlusUnit.app J.complex := by
  have hs := (stalkLocalization D).hom.naturality v
  have hu := A.rightDerivedFunctorPlusUnit.naturality J.augmentation
  simp only [unitOnStalk, NatTrans.comp_app, isoWhiskerLeft_hom, whiskerLeft_app, whiskerRight_app,
    associator_inv_app, associator_hom_app, Functor.comp_obj, id_comp, assoc]
  rw [← A.rightDerivedFunctorPlus.map_comp, Iso.inv_hom_id_app_assoc]
  erw [reassoc_of% hs, ← hu]
  simp only [Functor.comp_map, Functor.map_comp, assoc]

/-- On the cochain side the derived functor maps a model morphism by
applying the functor termwise. -/
lemma derived_map_via_unit {I J : CochainComplex.Plus C} (v : I ⟶ J)
    [IsIso (A.rightDerivedFunctorPlusUnit.app I)] :
    A.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map v) =
      inv (A.rightDerivedFunctorPlusUnit.app I) ≫
        DerivedCategory.Plus.Q.map (A.mapCochainComplexPlus.map v) ≫
        A.rightDerivedFunctorPlusUnit.app J := by
  apply (cancel_epi (A.rightDerivedFunctorPlusUnit.app I)).mp
  rw [IsIso.hom_inv_id_assoc]
  exact (A.rightDerivedFunctorPlusUnit.naturality v).symm

/-- The termwise formula for the inverted leg of an acyclic-model roof. -/
lemma derived_inv_map_via_unit {I J : CochainComplex.Plus C} (v : I ⟶ J)
    [IsIso (DerivedCategory.Plus.Q.map v)]
    [IsIso (DerivedCategory.Plus.Q.map (A.mapCochainComplexPlus.map v))]
    [IsIso (A.rightDerivedFunctorPlusUnit.app J)] :
    A.rightDerivedFunctorPlus.map (inv (DerivedCategory.Plus.Q.map v)) =
      inv (A.rightDerivedFunctorPlusUnit.app J) ≫
        inv (DerivedCategory.Plus.Q.map (A.mapCochainComplexPlus.map v)) ≫
        A.rightDerivedFunctorPlusUnit.app I := by
  apply (cancel_epi (A.rightDerivedFunctorPlusUnit.app J)).mp
  rw [IsIso.hom_inv_id_assoc]
  apply (cancel_epi (DerivedCategory.Plus.Q.map (A.mapCochainComplexPlus.map v))).mp
  rw [IsIso.hom_inv_id_assoc]
  have hn := A.rightDerivedFunctorPlusUnit.naturality v
  change DerivedCategory.Plus.Q.map (A.mapCochainComplexPlus.map v) ≫
      A.rightDerivedFunctorPlusUnit.app J =
    A.rightDerivedFunctorPlusUnit.app I ≫ A.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map v) at hn
  rw [← assoc, hn, assoc, ← A.rightDerivedFunctorPlus.map_comp,
    IsIso.hom_inv_id, map_id]
  erw [comp_id]

end UnitNormalization

section Roof

open AdvancedHomologicalAlgebra.CechToCohomology (intUnit_isIso)

variable {X X' S : Scheme.{u}}

set_option maxHeartbeats 1000000 in
/-- The image of the coefficient unit is computed by applying direct image
to the two legs of the unit roof and inverting the replacement leg. -/
lemma derivedUnit_on_roof (a : X' ⟶ X) (f : X ⟶ S) {M : X.Modules}
    {I : Model M} {J : Model ((Scheme.Modules.pullback a).obj M)} (L : UnitModel a M I J) :
    let A := Scheme.Modules.pushforward a
    let F := Scheme.Modules.pushforward f
    let R := F.rightDerivedFunctorPlus
    let i := (stalkLocalization X.Modules).hom.app M ≫ DerivedCategory.Plus.Q.map I.augmentation
    let j := (stalkLocalization X'.Modules).hom.app _ ≫ DerivedCategory.Plus.Q.map J.augmentation
    let l := DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map L.lift)
    let r := DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map L.resolution)
    haveI := intUnit_isIso F I.complex I.injective
    haveI := pushforwardOfUnitModelResolution a f L
    R.map (pullbackUnit a M) ≫ R.map (A.rightDerivedFunctorPlus.map j) =
      R.map i ≫ inv (F.rightDerivedFunctorPlusUnit.app I.complex) ≫ l ≫ inv r ≫
        F.rightDerivedFunctorPlusUnit.app (A.mapCochainComplexPlus.obj J.complex) ≫
        R.map (A.rightDerivedFunctorPlusUnit.app J.complex) := by
  dsimp only
  let A := Scheme.Modules.pushforward a
  let F := Scheme.Modules.pushforward f
  let R := F.rightDerivedFunctorPlus
  let Q : CochainComplex.Plus X.Modules ⥤ DerivedCategory.Plus X.Modules := DerivedCategory.Plus.Q
  let i := (stalkLocalization X.Modules).hom.app M ≫ Q.map I.augmentation
  let j := (stalkLocalization X'.Modules).hom.app _ ≫ DerivedCategory.Plus.Q.map J.augmentation
  let v : M ⟶ A.obj ((Scheme.Modules.pullback a).obj M) :=
    (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M
  let m := (stalkComplex X.Modules).map v ≫ (mappedStalk A).hom.app _ ≫
    A.mapCochainComplexPlus.map J.augmentation
  let l := DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map L.lift)
  let r := DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map L.resolution)
  haveI := intUnit_isIso F I.complex I.injective
  haveI := intUnit_isIso F L.replacement L.injective
  haveI : IsIso r := pushforwardOfUnitModelResolution a f L
  haveI : IsIso (Q.map L.resolution) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso X.Modules) _ L.quasiIso
  have hc : i ≫ Q.map L.lift ≫ inv (Q.map L.resolution) =
      (stalkLocalization X.Modules).hom.app M ≫ Q.map m := by
    have hh : Q.map (I.augmentation ≫ L.lift) = Q.map (m ≫ L.resolution) := L.commutes
    simp only [Functor.map_comp] at hh
    dsimp only [i]
    erw [assoc, reassoc_of% hh, IsIso.hom_inv_id, comp_id]
  have hm : pullbackUnit a M ≫ A.rightDerivedFunctorPlus.map j =
      (stalkLocalization X.Modules).hom.app M ≫ Q.map m ≫
        A.rightDerivedFunctorPlusUnit.app J.complex := by
    unfold pullbackUnit
    rw [assoc]
    exact unitOnStalk_on_model A v J
  change R.map (pullbackUnit a M) ≫ R.map (A.rightDerivedFunctorPlus.map j) =
    R.map i ≫ inv (F.rightDerivedFunctorPlusUnit.app I.complex) ≫ l ≫ inv r ≫ _ ≫ _
  rw [← R.map_comp, hm, ← reassoc_of% hc]
  simp only [Functor.map_comp]
  rw [derived_map_via_unit F L.lift, derived_inv_map_via_unit F L.resolution]
  simp only [assoc, IsIso.hom_inv_id_assoc]
  rfl

open AdvancedHomologicalAlgebra.LieHochschildSerre (composition_unit_on_complex)

/-- The pushforward computed in the derived category on an injective model. -/
def derivedModelIso {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] {M : C} (I : Model M) :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj M) ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj I.complex) := by
  haveI : IsIso (DerivedCategory.Plus.Q.map I.augmentation) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ I.quasiIso
  haveI := intUnit_isIso F I.complex I.injective
  exact F.rightDerivedFunctorPlus.mapIso
    ((stalkLocalization C).app M ≪≫ asIso (DerivedCategory.Plus.Q.map I.augmentation)) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app I.complex)).symm

open AdvancedHomologicalAlgebra.CechToCohomology (intComputationIso intComputationDerivedIso)

lemma stalkLocalization_hom_app_eq_id {C : Type*} [Category* C] [Abelian C] (M : C) :
    (stalkLocalization C).hom.app M = 𝟙 _ := by
  apply DerivedCategory.Plus.ι.map_injective
  let Cι : DerivedCategory.Plus C ⥤ DerivedCategory C := DerivedCategory.Plus.ι
  let h := (Functor.FullyFaithful.ofFullyFaithful Cι).whiskeringRight C
  have hh := congrArg (fun t => t.app M)
    (h.map_preimage (X := DerivedCategory.Plus.singleFunctor C 0)
      (Y := stalkComplex C ⋙ DerivedCategory.Plus.Q) (DerivedCategory.singleFunctorIsoCompQ C 0).hom)
  erw [Cι.map_id]
  exact hh

/-- The computation on cochain models is the derived-model comparison
followed by the canonical identification of homology through localization. -/
lemma modelIso_hom_eq {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] {M : C} (I : Model M) (q : ℕ) :
    (modelIso F I q).hom = (natRightDerivedIso F q).inv.app M ≫
      (DerivedCategory.Plus.homologyFunctor D (q : ℤ)).map (derivedModelIso F I).hom ≫
      (localizedHomology D (q : ℤ)).hom.app (F.mapCochainComplexPlus.obj I.complex) := by
  unfold modelIso intComputationIso intComputationDerivedIso derivedModelIso
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom,
    stalkLocalization_hom_app_eq_id, id_comp]
  simp only [localizedHomology, DerivedCategory.Plus.QCompιIso, ObjectProperty.liftCompιIso,
    Iso.trans_hom, Iso.symm_hom, associator_hom_app, associator_inv_app, isoWhiskerRight_hom,
    isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app, Iso.refl_hom, NatTrans.id_app,
    NatTrans.comp_app, id_comp]
  erw [(DerivedCategory.homologyFunctor D (q : ℤ)).map_id, id_comp, id_comp]
  rfl

set_option maxHeartbeats 1000000 in
/-- The derived map on injective models is the localization of the cochain
roof, followed by the derived unit for the last pushforward. -/
lemma derivedComparison_on_roof {T : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S}
    {b : X' ⟶ T} {g : T ⟶ S} (h : a ≫ f = b ≫ g) {M : X.Modules}
    {I : Model M} {J : Model ((Scheme.Modules.pullback a).obj M)} (L : UnitModel a M I J) :
    let F := Scheme.Modules.pushforward f
    let B := Scheme.Modules.pushforward b
    let G := Scheme.Modules.pushforward g
    let l := DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map L.lift)
    let r := DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map L.resolution)
    let c := DerivedCategory.Plus.Q.map ((pushforwardSquare h).hom.mapCochainComplexPlus.app J.complex)
    haveI := pushforwardOfUnitModelResolution a f L
    derivedComparison h M ≫ G.rightDerivedFunctorPlus.map (derivedModelIso B J).hom =
      (derivedModelIso F I).hom ≫ l ≫ inv r ≫ c ≫
        G.rightDerivedFunctorPlusUnit.app (B.mapCochainComplexPlus.obj J.complex) := by
  dsimp only
  let A := Scheme.Modules.pushforward a
  let F := Scheme.Modules.pushforward f
  let B := Scheme.Modules.pushforward b
  let G := Scheme.Modules.pushforward g
  let τ := (pushforwardSquare h).hom
  let RF := F.rightDerivedFunctorPlus
  let RG := G.rightDerivedFunctorPlus
  let RA := A.rightDerivedFunctorPlus
  let RB := B.rightDerivedFunctorPlus
  let P := (composePushforward a f).inv
  let P' := (composePushforward b g).hom
  let J₀ := (DerivedCategory.Plus.singleFunctor X'.Modules 0).obj ((Scheme.Modules.pullback a).obj M)
  let J₁ := DerivedCategory.Plus.Q.obj J.complex
  let j : J₀ ⟶ J₁ :=
    (stalkLocalization X'.Modules).hom.app _ ≫ DerivedCategory.Plus.Q.map J.augmentation
  haveI := intUnit_isIso B J.complex J.injective
  haveI := intUnit_isIso F I.complex I.injective
  haveI := pushforwardOfUnitModelResolution a f L
  apply (cancel_mono (RG.map (B.rightDerivedFunctorPlusUnit.app J.complex))).mp
  have h1 : derivedComparison h M ≫ RG.map (RB.map j) =
      RF.map (pullbackUnit a M) ≫ RF.map (RA.map j) ≫ P.app J₁ ≫
        τ.rightDerivedFunctorPlus.app J₁ ≫ P'.app J₁ := by
    change (RF.map (pullbackUnit a M) ≫ P.app J₀ ≫ τ.rightDerivedFunctorPlus.app J₀ ≫
      P'.app J₀) ≫ RG.map (RB.map j) = _
    simp only [assoc]
    erw [← P'.naturality, ← τ.rightDerivedFunctorPlus.naturality_assoc, ← P.naturality_assoc]
    rfl
  have h2 :
      F.rightDerivedFunctorPlusUnit.app (A.mapCochainComplexPlus.obj J.complex) ≫
        RF.map (A.rightDerivedFunctorPlusUnit.app J.complex) ≫ P.app J₁ =
      (A ⋙ F).rightDerivedFunctorPlusUnit.app J.complex := by
    rw [← reassoc_of% (composition_unit_on_complex A F J.complex)]
    change _ ≫ (composePushforward a f).hom.app _ ≫ (composePushforward a f).inv.app _ = _
    rw [Iso.hom_inv_id_app, comp_id]
  have h3 := τ.rightDerivedFunctorPlus_fac_app J.complex
  have h4 := composition_unit_on_complex B G J.complex
  have hB : RG.map (derivedModelIso B J).hom ≫ RG.map (B.rightDerivedFunctorPlusUnit.app J.complex) =
      RG.map (RB.map j) := by
    rw [← RG.map_comp]
    congr 1
    change (RB.map j ≫ inv (B.rightDerivedFunctorPlusUnit.app J.complex)) ≫ _ = _
    rw [assoc, IsIso.inv_hom_id, comp_id]
  rw [assoc, hB, h1]
  have hroof := derivedUnit_on_roof a f L
  dsimp only at hroof
  erw [reassoc_of% hroof]
  simp only [assoc]
  erw [reassoc_of% h2, reassoc_of% h3]
  have h4' : (B ⋙ G).rightDerivedFunctorPlusUnit.app J.complex ≫ P'.app J₁ =
      G.rightDerivedFunctorPlusUnit.app (B.mapCochainComplexPlus.obj J.complex) ≫
        RG.map (B.rightDerivedFunctorPlusUnit.app J.complex) := h4
  erw [h4']
  simp only [derivedModelIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    asIso_hom, Iso.symm_hom, asIso_inv, assoc]
  rfl

end Roof

section Edge

variable {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  [Category* D] [Abelian D] (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P]

/-- Before localization, the comparison is the termwise map induced on
cohomology by passing from cycles to cohomology. -/
@[reassoc]
lemma edge_on_model (n : ℤ) (I : CochainComplex.Plus C) :
    (DerivedCategory.Plus.homologyFunctor D n).map (P.rightDerivedFunctorPlusUnit.app I) ≫
      (edge P n).app (DerivedCategory.Plus.Q.obj I) = (termwiseEdge P n).app I := by
  unfold edge
  dsimp only
  let H := DerivedCategory.Plus.homologyFunctor D n
  let η := whiskerRight P.rightDerivedFunctorPlusUnit H ≫ (Functor.associator _ _ _).hom
  have h : (CochainComplex.Plus.localizerMorphism C).Derives
      ((P.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙ H) := by
    intro K L v hv
    change IsIso (H.map (((CochainComplex.Plus.localizerMorphism C).functor ⋙
      P.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map v))
    have := CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus P v hv
    infer_instance
  letI := h.isRightDerivedFunctor_of_isIso η (fun K => by dsimp [η, H]; infer_instance)
  simpa only [η, NatTrans.comp_app, whiskerRight_app, associator_hom_app, comp_id] using
    (P.rightDerivedFunctorPlus ⋙ H).rightDerived_fac_app η (CochainComplex.Plus.quasiIso C)
      (DerivedCategory.Plus.homologyFunctor C n ⋙ P) (termwiseEdge P n) I

/-- Transport the edge on a localized model back to cochain homology. -/
lemma edge_on_model_homology (n : ℤ) (I : CochainComplex.Plus C) :
    (localizedHomology D n).inv.app (P.mapCochainComplexPlus.obj I) ≫
      (DerivedCategory.Plus.homologyFunctor D n).map (P.rightDerivedFunctorPlusUnit.app I) ≫
      (edge P n).app (DerivedCategory.Plus.Q.obj I) ≫
      P.map ((localizedHomology C n).hom.app I) =
    (termwiseHomology P n).app I.obj := by
  rw [edge_on_model_assoc]
  simp only [termwiseEdge, NatTrans.comp_app, associator_hom_app, associator_inv_app,
    whiskerLeft_app, whiskerRight_app, Functor.mapCochainComplexPlusCompι_hom_app,
    id_comp, assoc, Iso.inv_hom_id_app_assoc]
  rw [← P.map_comp, Iso.inv_hom_id_app, P.map_id]
  erw [(HomologicalComplex.homologyFunctor D (.up ℤ) n).map_id, id_comp, comp_id]
  rfl

omit [EnoughInjectives C] in
/-- Taking sections of a cochain roof agrees with applying sections to its
cohomology map when both images of the replacement leg are invertible. -/
lemma compareHomology_roof {K L R : ShortComplex C} (i : K ⟶ L) (r : R ⟶ L)
    [IsIso (ShortComplex.homologyMap r)]
    [IsIso (ShortComplex.homologyMap (P.mapShortComplex.map r))] :
    ShortComplex.homologyMap (P.mapShortComplex.map i) ≫
        inv (ShortComplex.homologyMap (P.mapShortComplex.map r)) ≫ compareHomology P R =
      compareHomology P K ≫ P.map (ShortComplex.homologyMap i ≫ inv (ShortComplex.homologyMap r)) := by
  have hInv : inv (ShortComplex.homologyMap (P.mapShortComplex.map r)) ≫ compareHomology P R =
      compareHomology P L ≫ P.map (inv (ShortComplex.homologyMap r)) := by
    apply (cancel_epi (ShortComplex.homologyMap (P.mapShortComplex.map r))).mp
    rw [IsIso.hom_inv_id_assoc, compareHomology_naturality_assoc, ← P.map_comp,
      IsIso.hom_inv_id, P.map_id, comp_id]
  rw [hInv, compareHomology_naturality_assoc, ← P.map_comp]

end Edge

section HomologyOfRoof

variable {X X' S T : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}

set_option maxHeartbeats 1200000 in
/-- The unadjointed map on models is obtained by taking homology of the
localized roof and then passing from homology of direct image to direct
image of homology. -/
lemma unadjointed_on_roof (h : a ≫ f = b ≫ g) (q : ℕ) {M : X.Modules}
    {I : Model M} {J : Model ((Scheme.Modules.pullback a).obj M)} (L : UnitModel a M I J) :
    let F := Scheme.Modules.pushforward f
    let B := Scheme.Modules.pushforward b
    let G := Scheme.Modules.pushforward g
    let H := DerivedCategory.Plus.homologyFunctor S.Modules (q : ℤ)
    let l := DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map L.lift)
    let r := DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map L.resolution)
    let c := DerivedCategory.Plus.Q.map ((pushforwardSquare h).hom.mapCochainComplexPlus.app J.complex)
    haveI := pushforwardOfUnitModelResolution a f L
    unadjointed h q M ≫ G.map (modelIso B J q).hom =
      (modelIso F I q).hom ≫
        (localizedHomology S.Modules (q : ℤ)).inv.app (F.mapCochainComplexPlus.obj I.complex) ≫
        H.map (l ≫ inv r ≫ c) ≫
        (localizedHomology S.Modules (q : ℤ)).hom.app
          (G.mapCochainComplexPlus.obj (B.mapCochainComplexPlus.obj J.complex)) ≫
        (termwiseHomology G (q : ℤ)).app ((B.mapCochainComplexPlus.obj J.complex).obj) := by
  dsimp only
  let G := Scheme.Modules.pushforward g
  let F := Scheme.Modules.pushforward f
  let B := Scheme.Modules.pushforward b
  let H := DerivedCategory.Plus.homologyFunctor S.Modules (q : ℤ)
  let HT := DerivedCategory.Plus.homologyFunctor T.Modules (q : ℤ)
  let m := (derivedModelIso B J).hom
  let K := B.mapCochainComplexPlus.obj J.complex
  let e := localizedHomology S.Modules (q : ℤ)
  let d := localizedHomology T.Modules (q : ℤ)
  have hn := (edge G (q : ℤ)).naturality m
  change H.map (G.rightDerivedFunctorPlus.map m) ≫ (edge G (q : ℤ)).app
      (DerivedCategory.Plus.Q.obj K) = _ ≫ G.map (HT.map m) at hn
  have hr := derivedComparison_on_roof h L
  dsimp only at hr
  unfold unadjointed
  rw [modelIso_hom_eq, modelIso_hom_eq]
  simp only [assoc]
  have hcancel : (natRightDerivedIso B q).hom.app ((Scheme.Modules.pullback a).obj M) ≫
      (natRightDerivedIso B q).inv.app ((Scheme.Modules.pullback a).obj M) ≫
      HT.map m ≫ d.hom.app K = HT.map m ≫ d.hom.app K := by simp
  erw [← G.map_comp, hcancel, G.map_comp, ← reassoc_of% hn, ← H.map_comp_assoc, hr]
  simp only [H.map_comp, Iso.hom_inv_id_app_assoc, assoc]
  have he := edge_on_model_homology G (q : ℤ) K
  rw [← he]
  erw [assoc, Iso.hom_inv_id_app_assoc]
  simp only [Functor.map_comp, assoc]
  rfl

/-- Exact passage from localized cohomology to cochain cohomology
conjugates the morphism of a roof to the expected homology maps. -/
lemma localizedHomology_roof {C : Type*} [Category* C] [Abelian C]
    {I J K L : CochainComplex.Plus C} (v : I ⟶ L) (r : K ⟶ L) (c : K ⟶ J)
    [IsIso (DerivedCategory.Plus.Q.map r)]
    (n : ℤ) :
    let H := DerivedCategory.Plus.homologyFunctor C n
    let E := HomologicalComplex.homologyFunctor C (.up ℤ) n
    let Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C := DerivedCategory.Plus.Q
    let e := localizedHomology C n
    haveI : IsIso (E.map r.hom) := by
      apply (isIso_comp_left_iff (e.hom.app K) _).mp
      have hnr : H.map (Q.map r) ≫ e.hom.app L = e.hom.app K ≫ E.map r.hom :=
        e.hom.naturality r
      rw [← hnr]
      infer_instance
    e.inv.app I ≫ H.map (Q.map v ≫ inv (Q.map r) ≫ Q.map c) ≫ e.hom.app J =
      E.map v.hom ≫ inv (E.map r.hom) ≫ E.map c.hom := by
  dsimp only
  let H := DerivedCategory.Plus.homologyFunctor C n
  let E := HomologicalComplex.homologyFunctor C (.up ℤ) n
  let Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C := DerivedCategory.Plus.Q
  let e := localizedHomology C n
  have hn (A B : CochainComplex.Plus C) (z : A ⟶ B) :
      H.map (Q.map z) ≫ e.hom.app B = e.hom.app A ≫ E.map z.hom :=
    e.hom.naturality z
  haveI : IsIso (E.map r.hom) := by
    apply (isIso_comp_left_iff (e.hom.app K) _).mp
    rw [← hn K L r]
    infer_instance
  have hnr : H.map (inv (Q.map r)) ≫ e.hom.app K =
      e.hom.app L ≫ inv (E.map r.hom) := by
    apply (cancel_epi (H.map (Q.map r))).mp
    rw [← H.map_comp_assoc, IsIso.hom_inv_id, H.map_id, id_comp, reassoc_of% (hn K L r),
      IsIso.hom_inv_id, comp_id]
  change e.inv.app I ≫ H.map (Q.map v ≫ inv (Q.map r) ≫ Q.map c) ≫ e.hom.app J = _
  simp only [H.map_comp, assoc]
  rw [hn K J c, reassoc_of% hnr, reassoc_of% (hn I L v), Iso.inv_hom_id_app_assoc]

/-- A morphism inverted by bounded-below localization induces an
isomorphism on the cohomology of its cochain models. -/
lemma cochainHomologyIsIso {C : Type*} [Category* C] [Abelian C]
    {I J : CochainComplex.Plus C} (r : I ⟶ J)
    [IsIso (DerivedCategory.Plus.Q.map r)] (n : ℤ) :
    IsIso ((HomologicalComplex.homologyFunctor C (.up ℤ) n).map r.hom) := by
  let e := localizedHomology C n
  apply (isIso_comp_left_iff (e.hom.app I) _).mp
  have hnr : (DerivedCategory.Plus.homologyFunctor C n).map (DerivedCategory.Plus.Q.map r) ≫
      e.hom.app J = e.hom.app I ≫ (HomologicalComplex.homologyFunctor C (.up ℤ) n).map r.hom :=
    e.hom.naturality r
  rw [← hnr]
  infer_instance

open SchemeFoundations.DerivedSchemeSections (sections)

set_option maxHeartbeats 1200000 in
/-- On an open of the base the adjoint comparison takes a cohomology class
of sections to the class obtained from the same coefficient-unit roof. -/
theorem onCochainModels : onCochainModelsType.{u} := by
  intro X X' S T a f b g h q M I J L
  dsimp only
  intro U
  let F := Scheme.Modules.pushforward f
  let B := Scheme.Modules.pushforward b
  let G := Scheme.Modules.pushforward g
  let E := sections U
  let V := HomologicalComplex.homologyFunctor S.Modules (.up ℤ) (q : ℤ)
  let VE := modelCohomology E q
  let v := F.mapCochainComplexPlus.map L.lift
  let r := F.mapCochainComplexPlus.map L.resolution
  let c := (pushforwardSquare h.w).hom.mapCochainComplexPlus.app J.complex
  let J' := (B.mapCochainComplexPlus.obj J.complex).obj
  haveI : IsIso (DerivedCategory.Plus.Q.map r) := pushforwardOfUnitModelResolution a f L
  haveI : IsIso (V.map r.hom) := cochainHomologyIsIso r (q : ℤ)
  haveI : IsIso (VE.map r.hom) := sectionsOfUnitModelResolution a f L U q
  have hu : (modelIso F I q).inv ≫ unadjointed h.w q M ≫ G.map (modelIso B J q).hom =
      V.map v.hom ≫ inv (V.map r.hom) ≫ V.map c.hom ≫
        (termwiseHomology G (q : ℤ)).app J' := by
    have hr := unadjointed_on_roof h.w q L
    dsimp only at hr
    have hs := localizedHomology_roof v r c (q : ℤ)
    dsimp only at hs
    erw [hr, Iso.inv_hom_id_assoc, reassoc_of% hs]
  refine ⟨(show IsIso (VE.map r.hom) from inferInstance), _, rfl, ?_⟩
  change (VE.map v.hom ≫ inv (VE.map r.hom) ≫ VE.map c.hom) ≫
      (termwiseHomology E (q : ℤ)).app _ ≫ E.map ((termwiseHomology G (q : ℤ)).app J') =
    (termwiseHomology E (q : ℤ)).app _ ≫
      E.map ((modelIso F I q).inv ≫ unadjointed h.w q M ≫ G.map (modelIso B J q).hom)
  have hc := (termwiseHomology E (q : ℤ)).naturality c.hom
  change VE.map c.hom ≫ (termwiseHomology E (q : ℤ)).app _ =
      (termwiseHomology E (q : ℤ)).app _ ≫ E.map (V.map c.hom) at hc
  let sc := HomologicalComplex.shortComplexFunctor S.Modules (.up ℤ) (q : ℤ)
  letI : IsIso (ShortComplex.homologyMap (sc.map r.hom)) :=
    inferInstanceAs (IsIso (V.map r.hom))
  letI : IsIso (ShortComplex.homologyMap (E.mapShortComplex.map (sc.map r.hom))) :=
    inferInstanceAs (IsIso (VE.map r.hom))
  have hv := compareHomology_roof E (sc.map v.hom) (sc.map r.hom)
  change VE.map v.hom ≫ inv (VE.map r.hom) ≫ (termwiseHomology E (q : ℤ)).app _ =
      (termwiseHomology E (q : ℤ)).app _ ≫ E.map (V.map v.hom ≫ inv (V.map r.hom)) at hv
  simp only [assoc]
  erw [hu, reassoc_of% hc, reassoc_of% hv]
  simp only [E.map_comp, assoc]
  rfl

end HomologyOfRoof

section Transitivity

open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)
open Specs.SchemeFoundations.DerivedBaseChangePasting (mergePushforward)

private theorem normalizedEdge {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [Category* D] [Abelian D] (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] (q : ℤ) :
    Specs.SchemeFoundations.RightDerivedHomologyEdgeCoherence.IsNormalized P q (edge P q) :=
  edge_on_model_homology P q

variable {A B C : Scheme.{u}}

/-- Passing to the homology sheaves of a composite derived pushforward agrees
with applying the two individual homology comparisons. -/
private lemma edge_merge (g₂ : A ⟶ B) (g : B ⟶ C)
    (K : DerivedCategory.Plus A.Modules) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor C.Modules q).map ((mergePushforward g₂ g).hom.app K) ≫
        (edge (Scheme.Modules.pushforward (g₂ ≫ g)) q).app K =
      (edge (Scheme.Modules.pushforward g) q).app ((derivedPushforwardValue g₂).obj K) ≫
        (Scheme.Modules.pushforward g).map ((edge (Scheme.Modules.pushforward g₂) q).app K) ≫
        (Scheme.Modules.pushforwardComp g₂ g).hom.app
          ((DerivedCategory.Plus.homologyFunctor A.Modules q).obj K) := by
  let P := Scheme.Modules.pushforward g₂
  let G := Scheme.Modules.pushforward g
  let F := Scheme.Modules.pushforward (g₂ ≫ g)
  let H := DerivedCategory.Plus.homologyFunctor C.Modules q
  let e := Scheme.Modules.pushforwardComp g₂ g
  let α := (Specs.SchemeFoundations.DerivedBaseChangePasting.composePushforward g₂ g).inv.app K
  have hcomp := SchemeFoundations.RightDerivedHomologyEdgeCoherence.composition
    P G q (edge P q) (edge G q) (edge (P ⋙ G) q)
    (normalizedEdge P q) (normalizedEdge G q) (normalizedEdge (P ⋙ G) q) K
  have hnat := SchemeFoundations.RightDerivedHomologyEdgeCoherence.naturalityIso
    (P ⋙ G) F e q (edge (P ⋙ G) q) (edge F q)
    (normalizedEdge _ q) (normalizedEdge F q) K
  change H.map (α ≫ e.hom.rightDerivedFunctorPlus.app K) ≫ (edge F q).app K = _
  rw [H.map_comp, assoc, hnat, hcomp]
  have hcancel : α ≫ (comparisonValue P G).app K = 𝟙 _ :=
    Iso.inv_hom_id_app (Specs.SchemeFoundations.DerivedBaseChangePasting.composePushforward g₂ g) K
  simp only [assoc]
  erw [← H.map_comp_assoc, hcancel, H.map_id, id_comp]

variable {X X' S T X₂ T₂ : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T}
  {g : T ⟶ S} {a₂ : X₂ ⟶ X'} {b₂ : X₂ ⟶ T₂} {g₂ : T₂ ⟶ T}

set_option maxHeartbeats 1000000 in
/-- The ordinary cohomology comparison is compatible with successive changes of base. -/
theorem transitivity : transitivityType.{u} := by
  intro X X' S T X₂ T₂ a f b g a₂ b₂ g₂ h h₂ q M
  dsimp only
  let n : ℤ := q
  let N := (Scheme.Modules.pullback a).obj M
  let N₂ := (Scheme.Modules.pullback a₂).obj N
  let v := (Scheme.Modules.pullbackComp a₂ a).hom.app M
  let s₂ := (DerivedCategory.Plus.singleFunctor X₂.Modules 0).map v
  let F := Scheme.Modules.pushforward f
  let G := Scheme.Modules.pushforward g
  let G₂ := Scheme.Modules.pushforward g₂
  let B₁ := Scheme.Modules.pushforward b
  let B₂ := Scheme.Modules.pushforward b₂
  let G₀ := Scheme.Modules.pushforward (g₂ ≫ g)
  let H := DerivedCategory.Plus.homologyFunctor S.Modules n
  let H₁ := DerivedCategory.Plus.homologyFunctor T.Modules n
  let H₂ := DerivedCategory.Plus.homologyFunctor T₂.Modules n
  let Y := B₁.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor X'.Modules 0).obj N)
  let Z := B₂.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor X₂.Modules 0).obj N₂)
  let β := B₂.rightDerivedFunctorPlus.map s₂
  let δ₁ := derivedComparison h.w M
  let δ₂ := derivedComparison h₂.w N
  let δ₀ := derivedComparison (h₂.paste_horiz h).w M
  let gcomp := Scheme.Modules.pushforwardComp g₂ g
  let μ := mergePushforward g₂ g
  let eF := (natRightDerivedIso F q).app M
  let eB := (natRightDerivedIso B₁ q).app N
  let eB₂ := (natRightDerivedIso B₂ q).app N₂
  let eB₀ := (natRightDerivedIso B₂ q).app ((Scheme.Modules.pullback (a₂ ≫ a)).obj M)
  have hpaste := SchemeFoundations.DerivedBaseChangePasting.pasting h h₂ M
  change δ₁ ≫ G.rightDerivedFunctorPlus.map δ₂ ≫ μ.hom.app Z ≫
    G₀.rightDerivedFunctorPlus.map β = δ₀ at hpaste
  have hmove := (edge G n).naturality δ₂
  change H.map (G.rightDerivedFunctorPlus.map δ₂) ≫ (edge G n).app (G₂.rightDerivedFunctorPlus.obj Z) =
    (edge G n).app Y ≫ G.map (H₁.map δ₂) at hmove
  have hmove₀ := (edge G₀ n).naturality β
  change H.map (G₀.rightDerivedFunctorPlus.map β) ≫ (edge G₀ n).app _ =
    (edge G₀ n).app Z ≫ G₀.map (H₂.map β) at hmove₀
  have hcomp : H.map (μ.hom.app Z) ≫ (edge G₀ n).app Z =
      (edge G n).app (G₂.rightDerivedFunctorPlus.obj Z) ≫
        G.map ((edge G₂ n).app Z) ≫ gcomp.hom.app (H₂.obj Z) := edge_merge g₂ g Z n
  have he := (natRightDerivedIso B₂ q).hom.naturality v
  change H₂.map β ≫ eB₀.hom = eB₂.hom ≫ (B₂.rightDerived q).map v at he
  have hg := gcomp.hom.naturality eB₂.hom
  change G.map (G₂.map eB₂.hom) ≫ gcomp.hom.app _ =
    gcomp.hom.app (H₂.obj Z) ≫ G₀.map eB₂.hom at hg
  change (eF.inv ≫ H.map δ₁ ≫ (edge G n).app Y ≫ G.map eB.hom) ≫
      G.map (eB.inv ≫ H₁.map δ₂ ≫ (edge G₂ n).app Z ≫ G₂.map eB₂.hom) ≫
      gcomp.hom.app _ ≫ G₀.map ((B₂.rightDerived q).map v) =
    eF.inv ≫ H.map δ₀ ≫ (edge G₀ n).app _ ≫ G₀.map eB₀.hom
  simp only [assoc]
  rw [← G.map_comp_assoc, Iso.hom_inv_id_assoc]
  simp only [G.map_comp, assoc]
  rw [← reassoc_of% hmove, reassoc_of% hg]
  rw [← G₀.map_comp, ← he, G₀.map_comp, ← reassoc_of% hcomp]
  rw [← reassoc_of% hmove₀]
  simp only [← H.map_comp_assoc]
  rw [hpaste]
  rfl

end Transitivity

section OpenRestriction

open Scheme.Modules (pushforward pullbackPushforwardAdjunction)
open private mappedStalk_ι mappedStalk_comp mappedStalk_natTrans from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedBaseChangePasting
open private compareHomology_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RightDerivedHomologyEdgeCoherence

local notation "Cplx" => Functor.mapCochainComplexPlus

/-- Mapping the degree-zero model commutes with the ordinary unit. -/
private lemma openMappedUnit {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] (L : C ⥤ D) (G : D ⥤ C) [L.Additive] [G.Additive]
    (adj : L ⊣ G) (M : C) :
    (stalkComplex C).map (adj.unit.app M) ≫ (mappedStalk G).hom.app (L.obj M) ≫
        (Cplx G).map ((mappedStalk L).hom.app M) =
      adj.unit.mapCochainComplexPlus.app ((stalkComplex C).obj M) := by
  rw [mappedStalk_comp L G M, ← mappedStalk_natTrans adj.unit M]
  have hh : (mappedStalk (𝟭 C)).hom.app M = 𝟙 _ := by
    apply (CochainComplex.Plus.ι C).map_injective
    rw [(CochainComplex.Plus.ι C).map_id, mappedStalk_ι]
    exact HomologicalComplex.singleMapHomologicalComplex_id_inv_app (.up ℤ) 0 M
  rw [hh, id_comp]

/-- The homology comparison of an exact functor is an isomorphism. -/
private lemma openCompareHomologyIsIso {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] (K : ShortComplex C) : IsIso (compareHomology L K) := by
  let d := (ShortComplex.LeftHomologyData.canonical K).map L
  have e : compareCycles L K = d.cyclesIso.hom := by
    apply (cancel_mono (L.map K.iCycles)).mp
    rw [compareCycles_i]
    exact d.cyclesIso_hom_comp_i.symm
  have h : compareHomology L K = d.homologyIso.hom := by
    apply (cancel_epi (K.map L).homologyπ).mp
    rw [compareHomology_π, e, ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
    rfl
  rw [h]
  infer_instance

/-- Passing to homology commutes with taking the mate, after the comparison
from homology of pullback to pullback of homology. -/
private lemma openHomologyMate {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {L : C ⥤ D} {G : D ⥤ C} [L.Additive] [G.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteLimits G] (adj : L ⊣ G)
    {K : CochainComplex C ℤ} {J : CochainComplex.Plus D}
    (v : K ⟶ (G.mapHomologicalComplex (.up ℤ)).obj J.obj) (n : ℤ) :
    compareHomology L (K.sc n) ≫
      (adj.homEquiv _ _).symm
        (HomologicalComplex.homologyMap v n ≫ (termwiseHomology G n).app J.obj) =
    HomologicalComplex.homologyMap
      ((L.mapHomologicalComplex (.up ℤ)).map v ≫
        (adj.counit.mapHomologicalComplex (.up ℤ)).app J.obj) n := by
  let S := K.sc n
  let T := J.obj.sc n
  let v' : S ⟶ T.map G := (HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map v
  let e : T.map (G ⋙ L) ⟶ T.map (𝟭 D) :=
    (HomologicalComplex.shortComplexFunctor D (.up ℤ) n).map
    ((adj.counit.mapHomologicalComplex (.up ℤ)).app J.obj)
  change compareHomology L S ≫
      (adj.homEquiv _ _).symm (ShortComplex.homologyMap v' ≫ compareHomology G T) =
    ShortComplex.homologyMap (L.mapShortComplex.map v' ≫ e)
  simp only [adj.homEquiv_counit, L.map_comp, Category.assoc]
  have hcomp : compareHomology (G ⋙ L) T =
      compareHomology L (T.map G) ≫ L.map (compareHomology G T) :=
    compareHomology_comp G L T
  rw [← compareHomology_naturality_assoc L v', ← reassoc_of% hcomp,
    ShortComplex.homologyMap_comp]
  have h : ShortComplex.homologyMap e ≫ compareHomology (𝟭 D) T =
      compareHomology (G ⋙ L) T ≫ adj.counit.app T.homology :=
    SchemeFoundations.RightDerivedHomologyEdgeCoherence.cochainNaturality
      (G ⋙ L) (𝟭 D) adj.counit n J
  have hid : compareHomology (𝟭 D) T = 𝟙 _ := by
    apply (cancel_epi (T.map (𝟭 D)).homologyπ).mp
    rw [comp_id, compareHomology_π]
    have hi : compareCycles (𝟭 D) T = 𝟙 _ := by
      apply (cancel_mono ((𝟭 D).map T.iCycles)).mp
      rw [id_comp, compareCycles_i]
      rfl
    rw [hi, id_comp]
    rfl
  rw [hid, comp_id] at h
  rw [h]

variable {X X' S T : Scheme.{u}} {a : X' ⟶ X} {b : X' ⟶ T}
  {f : X ⟶ S} {g : T ⟶ S}

/-- The restriction of an injective model to an open subscheme. -/
private def openPullbackModel [IsOpenImmersion a] [PreservesFiniteLimits (Scheme.Modules.pullback a)]
    [PreservesFiniteColimits (Scheme.Modules.pullback a)] {M : X.Modules} (I : Model M) :
    Model ((Scheme.Modules.pullback a).obj M) where
  complex := (Cplx (Scheme.Modules.pullback a)).obj I.complex
  augmentation := (mappedStalk (Scheme.Modules.pullback a)).hom.app M ≫ (Cplx (Scheme.Modules.pullback a)).map I.augmentation
  quasiIso := by
    letI := I.quasiIso
    change QuasiIso (((mappedStalk (Scheme.Modules.pullback a)).hom.app M).hom ≫
      ((Scheme.Modules.pullback a).mapHomologicalComplex (.up ℤ)).map I.augmentation.hom)
    infer_instance
  injective i := SchemeFoundations.OpenDirectImageMate.openPullbackInjective a _ (I.injective i)

/-- The cochain unit lands in an injective model already for an open immersion. -/
private def openPullbackUnitModel [IsOpenImmersion a] [PreservesFiniteLimits (Scheme.Modules.pullback a)]
    [PreservesFiniteColimits (Scheme.Modules.pullback a)] {M : X.Modules} (I : Model M) :
    UnitModel a M I (openPullbackModel (a := a) I) where
  replacement := (Cplx (pushforward a)).obj ((Cplx (Scheme.Modules.pullback a)).obj I.complex)
  injective i := (pullbackPushforwardAdjunction a).map_injective _
    ((openPullbackModel (a := a) I).injective i)
  resolution := 𝟙 _
  quasiIso := by
    change QuasiIso (𝟙 ((Cplx (pushforward a)).obj (openPullbackModel (a := a) I).complex).obj)
    infer_instance
  lift := (pullbackPushforwardAdjunction a).unit.mapCochainComplexPlus.app I.complex
  commutes := by
    apply congrArg DerivedCategory.Plus.Q.map
    symm
    let A := pushforward a
    let P := Scheme.Modules.pullback a
    let η := (pullbackPushforwardAdjunction a).unit.mapCochainComplexPlus
    change (stalkComplex X.Modules).map ((pullbackPushforwardAdjunction a).unit.app M) ≫
      (mappedStalk A).hom.app _ ≫
      (Cplx A).map ((mappedStalk P).hom.app M ≫ (Cplx P).map I.augmentation) ≫ 𝟙 _ =
      I.augmentation ≫ η.app I.complex
    rw [comp_id, (Cplx A).map_comp]
    have hm := reassoc_of% (openMappedUnit P A (pullbackPushforwardAdjunction a) M)
    erw [hm]
    exact (η.naturality I.augmentation).symm

set_option maxHeartbeats 1400000 in
/-- On open restriction, the roof has an identity replacement leg. -/
private lemma open_unadjointed_model (h : IsPullback a b f g)
    [IsOpenImmersion a] [PreservesFiniteLimits (Scheme.Modules.pullback a)]
    [PreservesFiniteColimits (Scheme.Modules.pullback a)] (q : ℕ) {M : X.Modules} (I : Model M) :
    let J := openPullbackModel (a := a) I
    let U := openPullbackUnitModel (a := a) I
    let F := pushforward f
    let B := pushforward b
    let G := pushforward g
    let v := (Cplx F).map U.lift ≫ (pushforwardSquare h.w).hom.mapCochainComplexPlus.app J.complex
    unadjointed h.w q M ≫ G.map (modelIso B J q).hom =
      (modelIso F I q).hom ≫ HomologicalComplex.homologyMap v.hom (q : ℤ) ≫
        (termwiseHomology G (q : ℤ)).app ((Cplx B).obj J.complex).obj := by
  dsimp only
  let J := openPullbackModel (a := a) I
  let U := openPullbackUnitModel (a := a) I
  let F := pushforward f
  let B := pushforward b
  let G := pushforward g
  let Q : CochainComplex.Plus S.Modules ⥤ DerivedCategory.Plus S.Modules := DerivedCategory.Plus.Q
  let H := DerivedCategory.Plus.homologyFunctor S.Modules (q : ℤ)
  let e := localizedHomology S.Modules (q : ℤ)
  let K := (Cplx F).obj I.complex
  let K' := (Cplx G).obj ((Cplx B).obj J.complex)
  let l := (Cplx F).map U.lift
  let c := (pushforwardSquare h.w).hom.mapCochainComplexPlus.app J.complex
  haveI := pushforwardOfUnitModelResolution a f U
  let K₀ := (Cplx F).obj ((Cplx (pushforward a)).obj J.complex)
  have hr : Q.map ((Cplx F).map U.resolution) = 𝟙 (Q.obj K₀) := by
    change Q.map ((Cplx F).map (𝟙 _)) = 𝟙 _
    rw [(Cplx F).map_id, Q.map_id]
  have hi : inv (Q.map ((Cplx F).map U.resolution)) = 𝟙 (Q.obj K₀) := by
    apply IsIso.inv_eq_of_hom_inv_id
    erw [hr, Category.id_comp]
  have hroof : Q.map l ≫ inv (Q.map ((Cplx F).map U.resolution)) ≫ Q.map c =
      Q.map (l ≫ c) := by
    erw [hi, Category.id_comp, Q.map_comp]
  have hw := unadjointed_on_roof h.w q U
  change unadjointed h.w q M ≫ G.map (modelIso B J q).hom = _ ≫ e.inv.app K ≫
    H.map (Q.map l ≫ inv (Q.map ((Cplx F).map U.resolution)) ≫ Q.map c) ≫
    e.hom.app K' ≫ _ at hw
  erw [hroof] at hw
  have hn : H.map (Q.map (l ≫ c)) ≫ e.hom.app K' =
      e.hom.app K ≫ HomologicalComplex.homologyMap (l ≫ c).hom (q : ℤ) :=
    e.hom.naturality (l ≫ c)
  rw [reassoc_of% hn, Iso.inv_hom_id_app_assoc] at hw
  exact hw

set_option maxHeartbeats 1400000 in
private lemma openCochainMateIsIso (h : IsPullback a b f g) [IsOpenImmersion g]
    [IsOpenImmersion a] [PreservesFiniteLimits (Scheme.Modules.pullback a)] [PreservesFiniteColimits (Scheme.Modules.pullback a)]
    {M : X.Modules} (I : Model M) :
    let J := openPullbackModel (a := a) I
    let U := openPullbackUnitModel (a := a) I
    let F := pushforward f
    let B := pushforward b
    let L := Scheme.Modules.pullback g
    let v := (Cplx F).map U.lift ≫ (pushforwardSquare h.w).hom.mapCochainComplexPlus.app J.complex
    IsIso ((L.mapHomologicalComplex (.up ℤ)).map v.hom ≫
      ((pullbackPushforwardAdjunction g).counit.mapHomologicalComplex (.up ℤ)).app
        ((Cplx B).obj J.complex).obj) := by
  dsimp only
  refine @HomologicalComplex.Hom.isIso_of_components ℤ T.Modules _ _ (.up ℤ) _ _ _ ?_
  intro i
  haveI := SchemeFoundations.OpenDirectImageMate.comparisonIsIso h
  let N := I.complex.obj.X i
  change IsIso ((Scheme.Modules.pullback g).map
    ((pushforward f).map ((pullbackPushforwardAdjunction a).unit.app N) ≫
      (pushforwardSquare h.w).hom.app ((Scheme.Modules.pullback a).obj N)) ≫
      (pullbackPushforwardAdjunction g).counit.app ((pushforward b).obj ((Scheme.Modules.pullback a).obj N)))
  have he : (Specs.SchemeFoundations.OpenDirectImageMate.comparisonValue h.w).app N =
      (Scheme.Modules.pullback g).map
        ((pushforward f).map ((pullbackPushforwardAdjunction a).unit.app N) ≫
          (pushforwardSquare h.w).hom.app ((Scheme.Modules.pullback a).obj N)) ≫
        (pullbackPushforwardAdjunction g).counit.app ((pushforward b).obj ((Scheme.Modules.pullback a).obj N)) := by
    simp only [Specs.SchemeFoundations.OpenDirectImageMate.comparisonValue,
      Specs.SchemeFoundations.OpenDirectImageMate.unadjointedValue, NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app, comp_obj, associator_hom_app, associator_inv_app,
      leftUnitor_inv_app, rightUnitor_hom_app, Category.id_comp, Category.comp_id]
    rfl
  rw [← he]
  infer_instance

set_option maxHeartbeats 1400000 in
/-- Restriction of the higher direct-image comparison to a base open is invertible. -/
theorem openRestriction : openRestrictionType.{u} := by
  intro X X' S T a f b g h hg q M
  letI := SchemeFoundations.OpenDirectImageMate.leftOpenImmersion h
  letI := (SchemeFoundations.OpenDirectImageMate.openPullbackExact a).1
  letI := (SchemeFoundations.OpenDirectImageMate.openPullbackExact a).2
  letI := (SchemeFoundations.OpenDirectImageMate.openPullbackExact g).1
  letI := (SchemeFoundations.OpenDirectImageMate.openPullbackExact g).2
  obtain ⟨I⟩ := modelExists M
  let J := openPullbackModel (a := a) I
  let U := openPullbackUnitModel (a := a) I
  let F := pushforward f
  let B := pushforward b
  let L := Scheme.Modules.pullback g
  let G := pushforward g
  let adj : L ⊣ G := pullbackPushforwardAdjunction g
  let n : ℤ := q
  let K := (Cplx F).obj I.complex
  let K' := (Cplx B).obj J.complex
  let v : K ⟶ (Cplx G).obj K' :=
    (Cplx F).map U.lift ≫ (pushforwardSquare h.w).hom.mapCochainComplexPlus.app J.complex
  let u : K.obj.homology n ⟶ G.obj (K'.obj.homology n) :=
    HomologicalComplex.homologyMap v.hom n ≫ (termwiseHomology G n).app K'.obj
  let e : (F.rightDerived q).obj M ⟶ K.obj.homology n := (modelIso F I q).hom
  let d : (B.rightDerived q).obj ((Scheme.Modules.pullback a).obj M) ⟶ K'.obj.homology n :=
    (modelIso B J q).hom
  have hw : unadjointed h.w q M ≫ G.map d = e ≫ u := open_unadjointed_model h q I
  have hc : comparisonValueOnSquare h q M ≫ d =
      L.map e ≫ (adj.homEquiv _ _).symm u := by
    change (adj.homEquiv _ _).symm (unadjointed h.w q M) ≫ d = _
    rw [← adj.homEquiv_naturality_right_symm, hw]
    exact adj.homEquiv_naturality_left_symm e u
  haveI : IsIso ((L.mapHomologicalComplex (.up ℤ)).map v.hom ≫
      (adj.counit.mapHomologicalComplex (.up ℤ)).app K'.obj) :=
    openCochainMateIsIso h I
  haveI : IsIso (compareHomology L (K.obj.sc n)) :=
    openCompareHomologyIsIso L (K.obj.sc n)
  have hmate : IsIso ((adj.homEquiv _ _).symm u) := by
    apply (isIso_comp_left_iff (compareHomology L (K.obj.sc n)) _).mp
    have hm : IsIso ((HomologicalComplex.homologyFunctor T.Modules (.up ℤ) n).map
        ((L.mapHomologicalComplex (.up ℤ)).map v.hom ≫
          (adj.counit.mapHomologicalComplex (.up ℤ)).app K'.obj)) := inferInstance
    exact (openHomologyMate adj (J := K') v.hom n).symm ▸ hm
  apply (isIso_comp_right_iff _ d).mp
  rw [hc]
  letI : IsIso e := (modelIso F I q).isIso_hom
  exact IsIso.comp_isIso' (L.map_isIso e) hmate

end OpenRestriction

set_option maxHeartbeats 1000000 in
/-- On the actual residue-field fibre, taking global sections of the base-change
map gives the ordinary extension-of-scalars map on the stalk. Both identifications
use the specified unit and the cohomology class map on the injective model. -/
theorem residueFieldNormalization : residueFieldNormalizationType.{u} := by
  let φ : residueFieldComparisonType.{u} := fun {X S} f s q M => by
    let k := S.residueField s
    let g := S.fromSpecResidueField s
    let a := f.fiberι s
    let b := f.fiberToSpecResidueField s
    let E := spectrumSections k
    let R := (higherDirectImageValue f q).obj M
    let N := (Scheme.Modules.pullback a).obj M
    let h : IsPullback a b f g := IsPullback.of_hasPullback f g
    let e := ResiduePointModuleComparison.residuePullbackIso s R
    let d := Classical.choose (ResiduePointModuleComparison.derivedGlobalSections b N q)
    exact e.hom ≫ E.map (comparisonValueOnSquare h q M) ≫ d.inv
  refine ⟨φ, ?_⟩
  intro X S f s q M
  dsimp only
  let k := S.residueField s
  let g := S.fromSpecResidueField s
  let a := f.fiberι s
  let b := f.fiberToSpecResidueField s
  let E := spectrumSections k
  let R := (higherDirectImageValue f q).obj M
  let N := (Scheme.Modules.pullback a).obj M
  let h : IsPullback a b f g := IsPullback.of_hasPullback f g
  let e := ResiduePointModuleComparison.residuePullbackIso s R
  let d := Classical.choose (ResiduePointModuleComparison.derivedGlobalSections b N q)
  refine ⟨e, ResiduePointModuleComparison.residuePullbackIso_germ s R, ?_⟩
  intro J
  refine ⟨d, ?_, ?_⟩
  · exact (Classical.choose_spec (ResiduePointModuleComparison.derivedGlobalSections b N q))
      J.complex J.augmentation J.quasiIso J.injective
  · change (e.hom ≫ E.map (comparisonValueOnSquare h q M) ≫ d.inv) ≫ d.hom =
      e.hom ≫ E.map (comparisonValueOnSquare h q M)
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

section AffineSections

variable {A B : CommRingCat.{u}} (φ : A ⟶ B)

/-- Over spectra the sections of a direct image restrict scalars along
the corresponding ring map. -/
def spectrumPushforwardSections :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars.{u} φ.hom := by
  let a := (Scheme.ΓSpecIso A).inv.hom
  let b := (Scheme.ΓSpecIso B).inv.hom
  let f := (Spec.map φ).appTop.hom
  have hn := congrArg (fun v : A ⟶ Γ(Spec B, ⊤) => v.hom)
    (Scheme.ΓSpecIso_inv_naturality φ).symm
  have h : f.comp a = b.comp φ.hom := by
    simpa only [CommRingCat.hom_comp, a, b, f] using hn
  refine NatIso.ofComponents (fun M => ?_) (fun v => ?_)
  · let V := (_root_.SchemeFoundations.DerivedSchemeSections.sections (⊤ : (Spec B).Opens)).obj M
    exact (ModuleCat.restrictScalarsComp a f).symm.app V ≪≫
      ModuleCat.restrictScalarsComp'App φ.hom b (f.comp a) h V
  · ext x
    rfl

private def tildeThenPullbackAdjunction :=
  (tilde.adjunction (R := A)).comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))

private def extendScalarsThenTildeAdjunction :=
  (ModuleCat.extendRestrictScalarsAdj.{u,u,u} φ.hom).comp (tilde.adjunction (R := B))

/-- Pullback of an associated sheaf on affine schemes is associated to the
extension of scalars, via the mate of the global sections identification. -/
def affineAssociatedPullback :
    ModuleCat.extendScalars.{u,u,u} φ.hom ⋙ tilde.functor B ≅
      tilde.functor A ⋙ Scheme.Modules.pullback (Spec.map φ) :=
  (conjugateIsoEquiv (tildeThenPullbackAdjunction φ) (extendScalarsThenTildeAdjunction φ)).symm
    (spectrumPushforwardSections φ)

/-- Under the canonical associated-sheaf identification, the affine
comparison is adjoint to the section map of the sheaf comparison. The section
map is computed on the same injective models by `onCochainModels`. -/
theorem affineAssociatedAdjunction {X X' : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ Spec A}
    {b : X' ⟶ Spec B} (h : IsPullback a b f (Spec.map φ)) (q : ℕ) (M : X.Modules)
    (V : ModuleCat.{u} A) (e : tilde V ≅ (higherDirectImageValue f q).obj M) :
    let g := Spec.map φ
    let l := affineAssociatedPullback φ
    let map₁ := (Scheme.Modules.pullback g).map e.hom ≫ comparison h q M
    let cohomologyRestriction := e.hom ≫ unadjointed h.w q M
    (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _
      ((tilde.adjunction (R := B)).homEquiv _ _ (l.hom.app V ≫ map₁)) =
      (tilde.adjunction (R := A)).homEquiv _ _ cohomologyRestriction ≫
        (spectrumPushforwardSections φ).hom.app _ := by
  dsimp only
  let g := Spec.map φ
  let L := (tilde.functor A) ⋙ Scheme.Modules.pullback g
  let R := (Scheme.Modules.pushforward g) ⋙ moduleSpecΓFunctor (R := A)
  let l := (affineAssociatedPullback φ).hom
  let r := (spectrumPushforwardSections φ).hom
  let d₁ : L ⊣ R := tildeThenPullbackAdjunction φ
  let d₂ := extendScalarsThenTildeAdjunction φ
  let w := (Scheme.Modules.pullback g).map e.hom ≫ comparison h q M
  have hr : (conjugateEquiv d₁ d₂ l) = r := by
    change (conjugateEquiv d₁ d₂) ((conjugateEquiv d₁ d₂).symm r) = r
    exact Equiv.apply_symm_apply _ _
  have hw : d₂.homEquiv V _ (l.app V ≫ w) = d₁.homEquiv V _ w ≫ r.app _ := by
    rw [d₂.homEquiv_unit, d₁.homEquiv_unit, Functor.map_comp, ← assoc,
      ← unit_conjugateEquiv d₁ d₂ l, hr, assoc, ← r.naturality]
    exact (assoc _ _ _).symm
  have h₁ : d₁.homEquiv V _ w =
    (tilde.adjunction (R := A)).homEquiv _ _ (e.hom ≫ unadjointed h.w q M) := by
    change (tilde.adjunction (R := A)).homEquiv _ _
      ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ w) = _
    rw [show w = _ from rfl, Adjunction.homEquiv_naturality_left]
    simp only [g, comparison, comparisonValueOnSquare, Equiv.apply_symm_apply]
  rw [h₁] at hw
  exact hw

end AffineSections

end SchemeFoundations.HigherImageBaseChangeMap
