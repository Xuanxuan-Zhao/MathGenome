import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PointwiseAffineUnitRoof
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HigherImageBaseChangeMap
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SeparatedCohomologyLocalization
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex Opposite CategoryTheory.Functor
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open Specs.SchemeFoundations.PointwiseAffineUnitRoof

universe u

namespace SchemeFoundations.PointwiseAffineUnitRoof

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

private lemma mapHomologyIso_π {D E : Type*} [Category* D] [Category* E]
    [Abelian D] [Abelian E] (P : D ⥤ E) [P.Additive]
    (S : ShortComplex D) [P.PreservesLeftHomologyOf S] :
    (S.map P).homologyπ ≫ (S.mapHomologyIso P).hom =
      (S.mapCyclesIso P).hom ≫ P.map S.homologyπ := by
  let H := S.homologyData.left
  have hid : H.homologyIso.hom = 𝟙 S.homology := S.leftHomologyIso.inv_hom_id
  have hπ₀ : H.cyclesIso.hom ≫ H.π = S.homologyπ := by
    rw [← ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom, hid]
    exact Category.comp_id _
  have hc : (S.mapCyclesIso P).hom ≫ P.map H.cyclesIso.hom = (H.map P).cyclesIso.hom := by
    apply (cancel_mono (H.map P).i).mp
    change (_ ≫ P.map H.cyclesIso.hom) ≫ P.map H.i = (H.map P).cyclesIso.hom ≫ (H.map P).i
    rw [Category.assoc, ← P.map_comp, ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
      ShortComplex.mapCyclesIso_hom_iCycles, ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i]
  change (S.map P).homologyπ ≫ (H.map P).homologyIso.hom = _
  calc
    _ = (H.map P).cyclesIso.hom ≫ (H.map P).π :=
      (H.map P).homologyπ_comp_homologyIso_hom
    _ = ((S.mapCyclesIso P).hom ≫ P.map H.cyclesIso.hom) ≫ P.map H.π := by
      rw [hc]
      rfl
    _ = (S.mapCyclesIso P).hom ≫ P.map S.homologyπ := by
      rw [Category.assoc, ← P.map_comp, hπ₀]

private lemma compareHomology_eq_mapHomologyIso {D E : Type*} [Category* D] [Category* E]
    [Abelian D] [Abelian E] (P : D ⥤ E) [P.Additive] [PreservesFiniteLimits P]
    (S : ShortComplex D) [P.PreservesLeftHomologyOf S] :
    compareHomology P S = (S.mapHomologyIso P).hom := by
  rw [← cancel_epi (S.map P).homologyπ, compareHomology_π, mapHomologyIso_π]
  congr 1
  rw [← cancel_mono (P.map S.iCycles), compareCycles_i, ShortComplex.mapCyclesIso_hom_iCycles]

section SectionClasses

open Opposite TopologicalSpace
open _root_.Specs.SchemeFoundations.DerivedSchemeSections
open _root_.Specs.SchemeFoundations.SeparatedCohomologyLocalization (localCohomology)
open _root_.SchemeFoundations.SeparatedCohomologyLocalization (principalLocalization)
open private baseMap tildeToSheafification isIso_tildeToSheafification
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SeparatedCohomologyLocalization

private lemma compareHomology_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] (P : C ⥤ D) (Q : D ⥤ E)
    [P.Additive] [Q.Additive] [PreservesFiniteLimits P] [PreservesFiniteLimits Q]
    (S : ShortComplex C) :
    compareHomology (P ⋙ Q) S =
      compareHomology Q (S.map P) ≫ Q.map (compareHomology P S) := by
  let T := S.map P
  have h : compareCycles (P ⋙ Q) S = compareCycles Q T ≫ Q.map (compareCycles P S) := by
    apply (cancel_mono ((P ⋙ Q).map S.iCycles)).mp
    rw [compareCycles_i, Category.assoc]
    change _ = compareCycles Q T ≫ Q.map (compareCycles P S) ≫ Q.map (P.map S.iCycles)
    rw [← Q.map_comp, compareCycles_i, compareCycles_i]
    rfl
  apply (cancel_epi ((S.map (P ⋙ Q)).homologyπ)).mp
  rw [compareHomology_π, h, Category.assoc]
  change compareCycles Q T ≫ Q.map (compareCycles P S) ≫ Q.map (P.map S.homologyπ) =
    (T.map Q).homologyπ ≫ compareHomology Q T ≫ Q.map (compareHomology P S)
  rw [← Q.map_comp, compareHomology_π_assoc, ← Q.map_comp, compareHomology_π]

private lemma compareHomology_natIso {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {P Q : C ⥤ D} [P.Additive] [Q.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteLimits Q] (e : P ≅ Q) (S : ShortComplex C) :
    compareHomology P S ≫ e.hom.app S.homology =
      ShortComplex.homologyMap (S.mapNatTrans e.hom) ≫ compareHomology Q S := by
  let a := S.mapNatTrans e.hom
  have h : compareCycles P S ≫ e.hom.app S.cycles =
      ShortComplex.cyclesMap a ≫ compareCycles Q S := by
    apply (cancel_mono (Q.map S.iCycles)).mp
    rw [Category.assoc, ← e.hom.naturality, compareCycles_i_assoc, Category.assoc,
      compareCycles_i, ShortComplex.cyclesMap_i]
    rfl
  apply (cancel_epi (S.map P).homologyπ).mp
  rw [compareHomology_π_assoc, e.hom.naturality, ← Category.assoc,
    h, Category.assoc, ShortComplex.homologyπ_naturality_assoc, compareHomology_π]

private lemma evaluation_sheafification_unit_isIso {A : CommRingCat.{u}}
    (P : (Spec A).PresheafOfModules)
    (hP : ∀ a : A, IsLocalizedModule.Away a
      ((Specs.SchemeFoundations.SeparatedCohomologyLocalization.basePresheaf P).map
        (PrimeSpectrum.basicOpen a).leTop.op).hom) :
    let E := PresheafOfModules.evaluation.{u} (Spec A).ringCatSheaf.obj (op ⊤)
    IsIso (E.map ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (Spec A).ringCatSheaf.obj)).unit.app P)) := by
  let E := PresheafOfModules.evaluation.{u} (Spec A).ringCatSheaf.obj (op ⊤)
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (Spec A).ringCatSheaf.obj)).unit
  let v := baseMap (η.app P) |>.app (op ⊤)
  let adj := tilde.adjunction (R := A)
  let f := tildeToSheafification P
  letI : IsIso f := isIso_tildeToSheafification P hP
  have hv : adj.homEquiv _ _ f = v := by
    change adj.homEquiv _ _ ((tilde.functor A).map v ≫ adj.counit.app _) = _
    apply (adj.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    exact (adj.homEquiv_counit _ _ v).symm
  haveI : IsIso v := by
    rw [← hv, adj.homEquiv_unit]
    infer_instance
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (ConcreteCategory.isIso_iff_bijective v).mp inferInstance

set_option maxHeartbeats 800000 in
/-- On an affine base, the canonical map from cohomology of sections of a
pushforward resolution to sections of its cohomology sheaf is invertible. -/
private lemma sectionClassMap_isIso {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) [CompactSpace X] [IsSeparated p] (F : X.Modules)
    (hF : F.IsQuasicoherent) (I : Model F) (q : ℕ) :
    IsIso (sectionClassMap ⊤
      (((Scheme.Modules.pushforward p).mapHomologicalComplex (.up ℤ)).obj I.complex.obj) q) := by
  let Y := Spec A
  let P := Scheme.Modules.toPresheafOfModules Y
  let T := _root_.SchemeFoundations.DerivedSchemeSections.sheafify Y
  let E := PresheafOfModules.evaluation Y.ringCatSheaf.obj (op ⊤)
  let F₀ := Scheme.Modules.pushforward p
  let K := (F₀.mapHomologicalComplex (.up ℤ)).obj I.complex.obj
  let S := K.sc (q : ℤ)
  let η : T ⊣ P := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  haveI : PreservesFiniteLimits T := inferInstanceAs (PreservesFiniteLimits
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)))
  haveI : PreservesFiniteColimits T := inferInstanceAs (PreservesFiniteColimits
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)))
  letI : P.IsRightAdjoint := η.isRightAdjoint
  let e : P ⋙ T ≅ 𝟭 Y.Modules :=
    AdvancedHomologicalAlgebra.HigherDirectImageLocalDescription.forgetAssociateIso Y.ringCatSheaf
  letI : T.Additive := inferInstanceAs
    ((AdvancedHomologicalAlgebra.HigherDirectImageLocalTheory.associate Y.ringCatSheaf).Additive)
  letI : PreservesFiniteLimits (P ⋙ T) := comp_preservesFiniteLimits P T
  let t := compareHomology P S
  let v := η.homEquiv _ _ |>.symm t
  have h₀ : IsIso (compareHomology (𝟭 Y.Modules) S) := by
    rw [compareHomology_eq_mapHomologyIso]
    infer_instance
  have h₁ : IsIso (compareHomology (P ⋙ T) S) := by
    letI := h₀
    letI : (P ⋙ T).Additive := inferInstance
    letI : PreservesFiniteLimits (P ⋙ T) := comp_preservesFiniteLimits P T
    have h := compareHomology_natIso e S
    letI : IsIso (ShortComplex.homologyMap (S.mapNatTrans e.hom)) := by
      change IsIso ((ShortComplex.homologyFunctor _).map (S.mapNatIso e).hom)
      infer_instance
    exact IsIso.of_isIso_fac_right h
  have h₂ : IsIso (T.map t) := by
    letI := h₁
    rw [compareHomology_comp P T S] at h₁
    letI := h₁
    haveI : IsIso (compareHomology T (S.map P)) := by
      rw [compareHomology_eq_mapHomologyIso]
      infer_instance
    exact IsIso.of_isIso_comp_left (compareHomology T (S.map P)) _
  letI := h₂
  haveI : IsIso v := by
    change IsIso ((η.homEquiv _ _).symm t)
    rw [η.homEquiv_counit]
    infer_instance
  let a : localCohomology p F q ≅ (S.map P).homology := modelIso (F₀ ⋙ P) I q
  have hη : IsIso (E.map (η.unit.app (localCohomology p F q))) :=
    evaluation_sheafification_unit_isIso _ (principalLocalization p F hF q)
  haveI : IsIso (E.map (η.unit.app (S.map P).homology)) := by
    letI := hη
    have hn := congrArg E.map (η.unit.naturality a.hom)
    simp only [E.map_comp] at hn
    haveI : IsIso (E.map a.hom ≫ E.map (η.unit.app (S.map P).homology)) :=
      hn ▸ inferInstanceAs (IsIso (E.map (η.unit.app (localCohomology p F q)) ≫
        E.map ((T ⋙ P).map a.hom)))
    exact IsIso.of_isIso_comp_left (E.map a.hom) _
  haveI : IsIso (E.map t) := by
    have hv : t = η.unit.app _ ≫ P.map v := by
      change _ = _ ≫ P.map ((η.homEquiv _ _).symm t)
      rw [← η.homEquiv_unit, Equiv.apply_symm_apply]
    rw [hv, E.map_comp]
    infer_instance
  change IsIso (compareHomology (P ⋙ E) S)
  rw [compareHomology_comp P E S, compareHomology_eq_mapHomologyIso]
  infer_instance

end SectionClasses

section UnadjointedCohomologyRoof

open CategoryTheory.Category
open _root_.SchemeFoundations.HigherImageBaseChangeMap
  (pushforwardOfUnitModelResolution unadjointed_on_roof cochainHomologyIsIso
    localizedHomology_roof compareHomology_roof)

set_option maxHeartbeats 900000 in
private lemma unadjointed_sections_roof {X Y S T : Scheme.{u}}
    {a : Y ⟶ X} {p : X ⟶ S} {q : Y ⟶ T} {g : T ⟶ S}
    (h : IsPullback a q p g) (i : ℕ) {F : X.Modules}
    {I : Model F} {J : Model ((Scheme.Modules.pullback a).obj F)} (W : UnitModel a F I J)
    {D : Type*} [Category* D] [Abelian D] (E : S.Modules ⥤ D)
    [E.Additive] [PreservesFiniteLimits E]
    (hr : IsIso ((modelCohomology (Scheme.Modules.pushforward p ⋙ E) i).map
      W.resolution.hom)) :
    let P := Scheme.Modules.pushforward p
    let Q := Scheme.Modules.pushforward q
    let G := Scheme.Modules.pushforward g
    let V := modelCohomology E i
    let j := (Q.mapCochainComplexPlus.obj J.complex).obj
    let v := (P.mapCochainComplexPlus.map W.lift).hom
    let r := (P.mapCochainComplexPlus.map W.resolution).hom
    let c := ((pushforwardSquare h.w).hom.mapCochainComplexPlus.app J.complex).hom
    haveI : IsIso (V.map r) := hr
    (V.map v ≫ inv (V.map r) ≫ V.map c) ≫
        compareHomology (G ⋙ E) (j.sc (i : ℤ)) =
      compareHomology E (((P.mapCochainComplexPlus.obj I.complex).obj).sc (i : ℤ)) ≫
        E.map ((modelIso P I i).inv ≫ unadjointed h.w i F ≫
          G.map (modelIso Q J i).hom) := by
  dsimp only
  let P := Scheme.Modules.pushforward p
  let Q := Scheme.Modules.pushforward q
  let G := Scheme.Modules.pushforward g
  let V := modelCohomology E i
  let H := homologyFunctor S.Modules (.up ℤ) (i : ℤ)
  let j := (Q.mapCochainComplexPlus.obj J.complex).obj
  let v := P.mapCochainComplexPlus.map W.lift
  let r := P.mapCochainComplexPlus.map W.resolution
  let c := (pushforwardSquare h.w).hom.mapCochainComplexPlus.app J.complex
  letI : IsIso (DerivedCategory.Plus.Q.map r) := pushforwardOfUnitModelResolution a p W
  letI : IsIso (H.map r.hom) := cochainHomologyIsIso r _
  letI : IsIso (V.map r.hom) := hr
  have hu := unadjointed_on_roof h.w i W
  dsimp only at hu
  have ht := localizedHomology_roof v r c (i : ℤ)
  dsimp only at ht
  have hu' : (modelIso P I i).inv ≫ unadjointed h.w i F ≫ G.map (modelIso Q J i).hom =
      (H.map v.hom ≫ inv (H.map r.hom) ≫ H.map c.hom) ≫
        (termwiseHomology G (i : ℤ)).app j := by
    erw [hu, Iso.inv_hom_id_assoc, reassoc_of% ht]
    exact (assoc _ _ _).symm
  have hh := (termwiseHomology E (i : ℤ)).naturality c.hom
  change V.map c.hom ≫ compareHomology E ((G.mapCochainComplexPlus.obj (Q.mapCochainComplexPlus.obj J.complex)).obj.sc (i : ℤ)) =
    compareHomology E ((P.mapCochainComplexPlus.obj ((Scheme.Modules.pushforward a).mapCochainComplexPlus.obj J.complex)).obj.sc (i : ℤ)) ≫ E.map (H.map c.hom) at hh
  let sc := shortComplexFunctor S.Modules (.up ℤ) (i : ℤ)
  letI : IsIso (ShortComplex.homologyMap (sc.map r.hom)) := inferInstanceAs (IsIso (H.map r.hom))
  letI : IsIso (ShortComplex.homologyMap (E.mapShortComplex.map (sc.map r.hom))) :=
    inferInstanceAs (IsIso (V.map r.hom))
  have hv := compareHomology_roof E (sc.map v.hom) (sc.map r.hom)
  change V.map v.hom ≫ inv (V.map r.hom) ≫ compareHomology E
        ((P.mapCochainComplexPlus.obj ((Scheme.Modules.pushforward a).mapCochainComplexPlus.obj J.complex)).obj.sc (i : ℤ)) =
    compareHomology E ((P.mapCochainComplexPlus.obj I.complex).obj.sc (i : ℤ)) ≫ E.map (H.map v.hom ≫ inv (H.map r.hom)) at hv
  rw [hu', compareHomology_comp G E]
  simp only [Functor.map_comp, assoc]
  erw [reassoc_of% hh, reassoc_of% hv, Functor.map_comp]
  simp only [assoc]
  rfl

end UnadjointedCohomologyRoof


section AffineCoordinates

open SchemeFoundations.DerivedSchemeSections (sections)
open SchemeFoundations.HigherImageBaseChangeMap (sectionsOfUnitModelResolution)

variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}

/-- Change coordinates on the cohomology of the termwise section complexes. -/
private def modelCohomologyIso {C D : Type*} [Category* C] [Abelian C]
    [Category* D] [Abelian D] {P Q : C ⥤ D} [P.Additive] [Q.Additive]
    (e : P ≅ Q) (i : ℕ) : modelCohomology P i ≅ modelCohomology Q i :=
  isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) _

private lemma spectrumClassMap (K : CochainComplex (Spec A).Modules ℤ) (i : ℕ) :
    let E := sections (⊤ : (Spec A).Opens)
    let R := ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso A).inv.hom
    compareHomology (spectrumSections A) (K.sc (i : ℤ)) =
      ((((E.mapHomologicalComplex (.up ℤ)).obj K).sc (i : ℤ)).mapHomologyIso R).hom ≫
        R.map (sectionClassMap ⊤ K i) := by
  dsimp only
  unfold spectrumSections
  rw [compareHomology_comp, compareHomology_eq_mapHomologyIso]
  rfl

private lemma normalizedSectionMap_eq (p : X ⟶ Spec A) {F : X.Modules}
    (I : Model F) (i : ℕ) :
    let P := Scheme.Modules.pushforward p
    let E := spectrumSections A
    let K := (P.mapCochainComplexPlus.obj I.complex).obj
    normalizedSectionMap p I i =
      (modelCohomologyIso (structuralSectionsIso p) i).hom.app I.complex.obj ≫
        compareHomology E (K.sc (i : ℤ)) ≫ E.map (modelIso P I i).inv := by
  dsimp only
  rw [spectrumClassMap, normalizedSectionMap]
  simp only [assoc]
  rfl

theorem normalizedSectionMapIsIso : normalizedSectionMapIsIsoType.{u} := by
  intro A X p hp F hF I i
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let P := Scheme.Modules.pushforward p
  let K := (P.mapCochainComplexPlus.obj I.complex).obj
  let E := sections (⊤ : (Spec A).Opens)
  let R := ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso A).inv.hom
  letI : IsIso (sectionClassMap ⊤ K i) := sectionClassMap_isIso p F hF I i
  let α := (modelCohomologyIso (structuralSectionsIso p) i).app I.complex.obj
  let β := (((E.mapHomologicalComplex (.up ℤ)).obj K).sc (i : ℤ)).mapHomologyIso R
  let γ := R.mapIso (asIso (sectionClassMap ⊤ K i))
  let δ := (spectrumSections A).mapIso (modelIso P I i).symm
  let s := α ≪≫ β ≪≫ γ ≪≫ δ
  have hs : s.hom = normalizedSectionMap p I i := by
    change ((α.hom ≫ β.hom) ≫ γ.hom) ≫ δ.hom = _
    simp only [assoc]
    rfl
  rw [← hs]
  infer_instance

/-- Exact restriction of scalars commutes with cohomology, naturally in the complex. -/
private def cohomologyAfterRestrictIso {C D : Type*} [Category* C] [Abelian C]
    [Category* D] [Abelian D] (R : C ⥤ D) [R.Additive] [R.PreservesHomology] (i : ℕ) :
    modelCohomology R i ≅ homologyFunctor C (.up ℤ) (i : ℤ) ⋙ R :=
  NatIso.ofComponents (fun K => (K.sc (i : ℤ)).mapHomologyIso R)
    (fun f => ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor C (.up ℤ) (i : ℤ)).map f) R)

private lemma resolutionOnSpectrum (p : X ⟶ Spec A) (a : Y ⟶ X) {F : X.Modules}
    {I : Model F} {J : Model ((Scheme.Modules.pullback a).obj F)}
    (W : UnitModel a F I J) (i : ℕ) :
    IsIso ((modelCohomology (Scheme.Modules.pushforward p ⋙ spectrumSections A) i).map
      W.resolution.hom) := by
  let P := Scheme.Modules.pushforward p
  let E := sections (⊤ : (Spec A).Opens)
  let R := ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso A).inv.hom
  let V := modelCohomology (P ⋙ E) i
  let r := W.resolution.hom
  let c := (P ⋙ E).mapHomologicalComplex (.up ℤ)
  letI : IsIso (V.map r) := sectionsOfUnitModelResolution a p W ⊤ i
  let d := cohomologyAfterRestrictIso R i
  have hn := d.hom.naturality (c.map r)
  haveI : IsIso ((homologyFunctor _ (.up ℤ) (i : ℤ) ⋙ R).map (c.map r)) :=
    inferInstanceAs (IsIso (R.map (V.map r)))
  exact IsIso.of_isIso_fac_right hn

theorem resolutionOnSections : resolutionOnSectionsType.{u} := by
  intro A X Y p a F I J W i
  let e := modelCohomologyIso (structuralSectionsIso p) i
  letI := resolutionOnSpectrum p a W i
  exact IsIso.of_isIso_fac_right (e.hom.naturality W.resolution.hom)

end AffineCoordinates


section CoordinateCompatibility

open SchemeFoundations.HigherImageBaseChangeMap (spectrumPushforwardSections)

variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}

/-- The coordinate form of the affine direct image agrees with the map used by
the affine associated-sheaf adjunction. -/
theorem spectrumPushforwardSections_eq (φ : A ⟶ B) :
    spectrumPushforwardSectionsValue φ = spectrumPushforwardSections φ := rfl

set_option maxHeartbeats 550000 in
private lemma structuralSections_square (φ : A ⟶ B)
    {a : Y ⟶ X} {p : X ⟶ Spec A} {q : Y ⟶ Spec B}
    (h : a ≫ p = q ≫ Spec.map φ) (M : Y.Modules) :
    let P := Scheme.Modules.pushforward p
    let Q := Scheme.Modules.pushforward q
    let N := Scheme.Modules.pushforward a
    let E := spectrumSections A
    let R := ModuleCat.restrictScalars.{u} φ.hom
    let b := spectrumPushforwardSectionsValue φ
    let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk q) φ.hom a h
    let c : P.obj (N.obj M) ⟶ (Scheme.Modules.pushforward (Spec.map φ)).obj (Q.obj M) :=
      (pushforwardSquare h).hom.app M
    (structuralSectionsIso p).hom.app (N.obj M) ≫ E.map c ≫ b.hom.app (Q.obj M) =
      e.hom.app M ≫ R.map ((structuralSectionsIso q).hom.app M) := by
  dsimp only
  apply ModuleCat.hom_ext
  ext x
  change ((Scheme.Modules.pushforwardCongr h).hom.app M).app (⊤ : (Spec A).Opens) x = x
  rw [Scheme.Modules.pushforwardCongr_hom_app_app]
  change M.presheaf.map (𝟙 (op (⊤ : Y.Opens))) x = x
  exact ConcreteCategory.congr_hom (M.presheaf.map_id (op ⊤)) x

private lemma roof_naturality {C D : Type*} [Category* C] [Category* D]
    {P Q : C ⥤ D} (e : P ⟶ Q) {S T U : C} (v : S ⟶ U) (r : T ⟶ U)
    [IsIso (P.map r)] [IsIso (Q.map r)] :
    (P.map v ≫ inv (P.map r)) ≫ e.app T = e.app S ≫ (Q.map v ≫ inv (Q.map r)) := by
  have hr : inv (P.map r) ≫ e.app T = e.app U ≫ inv (Q.map r) := by
    apply (cancel_epi (P.map r)).mp
    rw [IsIso.hom_inv_id_assoc, ← assoc, e.naturality, assoc, IsIso.hom_inv_id, comp_id]
  rw [assoc, hr, ← e.naturality_assoc v]

private lemma compareHomology_on_complex_natIso {C D : Type*} [Category* C] [Abelian C]
    [Category* D] [Abelian D] {P Q : C ⥤ D} [P.Additive] [Q.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteLimits Q] (e : P ≅ Q)
    (K : CochainComplex C ℤ) (i : ℕ) :
    compareHomology P (K.sc (i : ℤ)) ≫ e.hom.app (K.homology (i : ℤ)) =
      (modelCohomologyIso e i).hom.app K ≫ compareHomology Q (K.sc (i : ℤ)) := by
  exact compareHomology_natIso e (K.sc (i : ℤ))

end CoordinateCompatibility


section AffineRoof

/-- Transport the class map around a commuting square of cochain maps.
Restriction of scalars contributes its canonical homology isomorphism. -/
private lemma targetClassCompatibility {C D E F : Type*}
    [Category* C] [Abelian C] [Category* D] [Abelian D]
    [Category* E] [Abelian E] [Category* F] [Abelian F]
    (G : C ⥤ D) (A : D ⥤ F) (B : C ⥤ E) (R : E ⥤ F)
    [G.Additive] [A.Additive] [B.Additive] [R.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteLimits A] [PreservesFiniteLimits B]
    [PreservesFiniteLimits R] [R.PreservesHomology]
    (b : G ⋙ A ≅ B ⋙ R) (K : CochainComplex C ℤ) (i : ℕ)
    {L M : CochainComplex F ℤ} {N : CochainComplex E ℤ}
    (ap : L ⟶ M) (c : M ⟶ ((G ⋙ A).mapHomologicalComplex (.up ℤ)).obj K)
    (e : L ⟶ (R.mapHomologicalComplex (.up ℤ)).obj N)
    (aq : N ⟶ (B.mapHomologicalComplex (.up ℤ)).obj K)
    (hc : ap ≫ c ≫ (b.hom.mapHomologicalComplex (.up ℤ)).app K =
      e ≫ (R.mapHomologicalComplex (.up ℤ)).map aq) :
    homologyMap ap (i : ℤ) ≫ homologyMap c (i : ℤ) ≫
        compareHomology (G ⋙ A) (K.sc (i : ℤ)) ≫ b.hom.app (K.homology (i : ℤ)) =
      homologyMap e (i : ℤ) ≫ ((N.sc (i : ℤ)).mapHomologyIso R).hom ≫
        R.map (homologyMap aq (i : ℤ) ≫ compareHomology B (K.sc (i : ℤ))) := by
  let T := homologyFunctor F (.up ℤ) (i : ℤ)
  let bK := (b.hom.mapHomologicalComplex (.up ℤ)).app K
  let Ra := (R.mapHomologicalComplex (.up ℤ)).map aq
  have he : T.map ap ≫ T.map c ≫ T.map bK = T.map e ≫ T.map Ra := by
    simp only [← T.map_comp]
    exact congrArg T.map hc
  have hb := compareHomology_on_complex_natIso b K i
  have ha := (cohomologyAfterRestrictIso R i).hom.naturality aq
  change T.map Ra ≫ ((((B.mapHomologicalComplex (.up ℤ)).obj K).sc
      (i : ℤ)).mapHomologyIso R).hom =
    ((N.sc (i : ℤ)).mapHomologyIso R).hom ≫ R.map (homologyMap aq (i : ℤ)) at ha
  change T.map ap ≫ T.map c ≫ compareHomology (G ⋙ A) (K.sc (i : ℤ)) ≫
      b.hom.app (K.homology (i : ℤ)) = _
  rw [hb]
  change T.map ap ≫ T.map c ≫ T.map bK ≫ compareHomology (B ⋙ R) (K.sc (i : ℤ)) = _
  rw [reassoc_of% he, compareHomology_comp B R, compareHomology_eq_mapHomologyIso]
  simp only [Functor.map_comp]
  change T.map e ≫ T.map Ra ≫
      ((((B.mapHomologicalComplex (.up ℤ)).obj K).sc (i : ℤ)).mapHomologyIso R).hom ≫
      R.map (compareHomology B (K.sc (i : ℤ))) = _
  rw [reassoc_of% ha]
  rfl

variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}

set_option maxHeartbeats 500000 in
private lemma structuralSections_cochainSquare (φ : A ⟶ B) {a : Y ⟶ X}
    {p : X ⟶ Spec A} {q : Y ⟶ Spec B} (h : a ≫ p = q ≫ Spec.map φ)
    (J : CochainComplex Y.Modules ℤ) :
    let P := Scheme.Modules.pushforward p
    let Q := Scheme.Modules.pushforward q
    let N := Scheme.Modules.pushforward a
    let G := Scheme.Modules.pushforward (Spec.map φ)
    let E := spectrumSections A
    let H := spectrumSections B
    let R := ModuleCat.restrictScalars.{u} φ.hom
    let b : G ⋙ E ≅ H ⋙ R := spectrumPushforwardSectionsValue φ
    let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk q) φ.hom a h
    let K := (Q.mapHomologicalComplex (.up ℤ)).obj J
    let NJ := (N.mapHomologicalComplex (.up ℤ)).obj J
    let c : ((P.mapHomologicalComplex (.up ℤ)).obj NJ) ⟶
        ((G.mapHomologicalComplex (.up ℤ)).obj K) :=
      ((pushforwardSquare h).hom.mapHomologicalComplex (.up ℤ)).app J
    let ap := ((structuralSectionsIso p).hom.mapHomologicalComplex (.up ℤ)).app NJ
    let aq := ((structuralSectionsIso q).hom.mapHomologicalComplex (.up ℤ)).app J
    let bc := (b.hom.mapHomologicalComplex (.up ℤ)).app K
    let ec := (e.hom.mapHomologicalComplex (.up ℤ)).app J
    ap ≫ (E.mapHomologicalComplex (.up ℤ)).map c ≫ bc =
      ec ≫ (R.mapHomologicalComplex (.up ℤ)).map aq := by
  dsimp only
  apply HomologicalComplex.hom_ext
  intro n
  exact structuralSections_square φ h (J.X n)

set_option maxHeartbeats 2300000 in
/-- Terminal sections of the sheaf comparison are given by the lift and
the inverse replacement leg in the chosen coefficient-unit roof. -/
theorem affineUnitRoof : affineUnitRoofType.{u} := by
  intro A B X Y φ a p q hp hq h F hF hFa I J W i
  dsimp only
  let P := Scheme.Modules.pushforward p
  let Q := Scheme.Modules.pushforward q
  let N := Scheme.Modules.pushforward a
  let G := Scheme.Modules.pushforward (Spec.map φ)
  let E := spectrumSections A
  let H := spectrumSections B
  let R := ModuleCat.restrictScalars.{u} φ.hom
  let b : G ⋙ E ≅ H ⋙ R := spectrumPushforwardSectionsValue φ
  let K := (Q.mapCochainComplexPlus.obj J.complex).obj
  let L := (P.mapCochainComplexPlus.obj I.complex).obj
  let C := modelCohomology (sectionsFunctor (Over.mk p)) i
  let C' := modelCohomology (P ⋙ E) i
  let V := modelCohomology E i
  let α := modelCohomologyIso (structuralSectionsIso p) i
  let l := W.lift.hom
  let r := W.resolution.hom
  let c := ((pushforwardSquare h.w).hom.mapCochainComplexPlus.app J.complex).hom
  letI hr : IsIso (C.map r) := resolutionOnSections p a W i
  letI hr' : IsIso (C'.map r) := resolutionOnSpectrum p a W i
  letI hi := normalizedSectionMapIsIso p F hF I i
  letI hj := normalizedSectionMapIsIso q _ hFa J i
  let sI := asIso (normalizedSectionMap p I i)
  let sJ := asIso (normalizedSectionMap q J i)
  refine ⟨hr, sI, sJ, rfl, rfl, ?_⟩
  have hh := unadjointed_sections_roof h i W E hr'
  dsimp only at hh
  have hb := b.hom.naturality (modelIso Q J i).inv
  change E.map (G.map (modelIso Q J i).inv) ≫ b.hom.app _ =
    b.hom.app (K.homology (i : ℤ)) ≫ R.map (H.map (modelIso Q J i).inv) at hb
  have htail :
      E.map (G.map (modelIso Q J i).hom) ≫ b.hom.app (K.homology (i : ℤ)) ≫
        R.map (H.map (modelIso Q J i).inv) = b.hom.app _ := by
    rw [← hb, ← E.map_comp_assoc, ← G.map_comp, Iso.hom_inv_id]
    simp
  have hu := congrArg (fun z => z ≫ b.hom.app (K.homology (i : ℤ)) ≫
      R.map (H.map (modelIso Q J i).inv)) hh.symm
  simp only [Functor.map_comp, assoc] at hu
  change compareHomology E (L.sc (i : ℤ)) ≫ E.map (modelIso P I i).inv ≫
      E.map (unadjointed h.w i F) ≫ E.map (G.map (modelIso Q J i).hom) ≫
        b.hom.app (K.homology (i : ℤ)) ≫ R.map (H.map (modelIso Q J i).inv) =
    C'.map l ≫ inv (C'.map r) ≫ V.map c ≫ compareHomology (G ⋙ E) (K.sc (i : ℤ)) ≫
      b.hom.app (K.homology (i : ℤ)) ≫ R.map (H.map (modelIso Q J i).inv) at hu
  rw [htail] at hu
  have hrw := roof_naturality α.hom l r
  change (C.map l ≫ inv (C.map r)) ≫ α.hom.app (N.mapCochainComplexPlus.obj J.complex).obj =
    α.hom.app I.complex.obj ≫ C'.map l ≫ inv (C'.map r) at hrw
  let T := homologyFunctor (ModuleCat.{u} A) (.up ℤ) (i : ℤ)
  let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk q) φ.hom a h.w
  let ap := ((structuralSectionsIso p).hom.mapHomologicalComplex (.up ℤ)).app
    (N.mapCochainComplexPlus.obj J.complex).obj
  let aq := ((structuralSectionsIso q).hom.mapHomologicalComplex (.up ℤ)).app J.complex.obj
  let ec := (e.hom.mapHomologicalComplex (.up ℤ)).app J.complex.obj
  let cm := (E.mapHomologicalComplex (.up ℤ)).map c
  have hc := structuralSections_cochainSquare φ h.w J.complex.obj
  dsimp only at hc
  let D := ((sectionsFunctor (Over.mk q)).mapHomologicalComplex (.up ℤ)).obj J.complex.obj
  have ht := targetClassCompatibility G E H R b K i (N := D) ap cm ec aq hc
  change T.map ap ≫ T.map cm ≫ compareHomology (G ⋙ E) (K.sc (i : ℤ)) ≫
      b.hom.app (K.homology (i : ℤ)) =
    T.map ec ≫ ((D.sc (i : ℤ)).mapHomologyIso R).hom ≫
      R.map (homologyMap aq (i : ℤ) ≫ compareHomology H (K.sc (i : ℤ))) at ht
  change normalizedSectionMap p I i ≫ (E.map (unadjointed h.w i F) ≫ b.hom.app _) =
    C.map l ≫ inv (C.map r) ≫ T.map ec ≫ ((D.sc (i : ℤ)).mapHomologyIso R).hom ≫
      R.map (normalizedSectionMap q J i)
  rw [normalizedSectionMap_eq p]
  simp only [assoc]
  change α.hom.app I.complex.obj ≫ compareHomology E (L.sc (i : ℤ)) ≫
      E.map (modelIso P I i).inv ≫ E.map (unadjointed h.w i F) ≫
        b.hom.app ((Q.rightDerived i).obj ((Scheme.Modules.pullback a).obj F)) = _
  rw [hu, ← reassoc_of% hrw]
  change (C.map l ≫ inv (C.map r)) ≫ T.map ap ≫ T.map cm ≫
      compareHomology (G ⋙ E) (K.sc (i : ℤ)) ≫
      b.hom.app (K.homology (i : ℤ)) ≫ R.map (H.map (modelIso Q J i).inv) = _
  rw [assoc, reassoc_of% ht, normalizedSectionMap_eq q]
  simp only [Functor.map_comp, assoc] <;> rfl

end AffineRoof

end SchemeFoundations.PointwiseAffineUnitRoof
