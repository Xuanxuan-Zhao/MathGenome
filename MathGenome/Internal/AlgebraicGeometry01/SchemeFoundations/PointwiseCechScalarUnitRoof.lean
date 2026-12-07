import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PointwiseCechScalarUnitRoof
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCechDerivedUnit
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HigherImageBaseChangeMap
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ChangeOfRings

universe u

namespace SchemeFoundations.PointwiseCechScalarUnitRoof

open _root_.Specs.SchemeFoundations.PointwiseCechScalarUnitRoof (homologyOnModels)
open _root_.Specs.SchemeFoundations.HigherImageBaseChangeMap
open _root_.SchemeFoundations.LocalMinimalFreeComplex (Complex tensorFunctor comparison)

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

section Cech

open _root_.Specs.SchemeFoundations.ProperPerfectCohomologyModel
open LinearAlgebraicGroups.Specs.OrderedCechComparison (intEmbedding)
open AdvancedHomologicalAlgebra.CechToCohomology (mapExtendIso mapExtendIso_hom_f)

private lemma comparison_adjoint_of_cochain_map {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) {K : LocalMinimalFreeComplex.Complex.{u,u} A} {L : LocalMinimalFreeComplex.Complex.{u,u} B}
    (c : (tensorFunctor φ).obj K ⟶ L)
    (v : K ⟶ ((ModuleCat.restrictScalars φ).mapHomologicalComplex (.up ℤ)).obj L)
    (h : ∀ n, (ModuleCat.extendRestrictScalarsAdj φ).homEquiv (K.X n) (L.X n) (c.f n) = v.f n)
    (j : ℤ) :
    (ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _
      (comparison φ K j ≫ homologyMap c j) =
    homologyMap v j ≫ ((L.sc j).mapHomologyIso (ModuleCat.restrictScalars φ)).hom := by
  let adj := ModuleCat.extendRestrictScalarsAdj φ
  let R := ModuleCat.restrictScalars φ
  let E := ModuleCat.extendScalars φ
  let T := (tensorFunctor φ).obj K
  let η := (ModuleCat.extendRestrictScalarsAdj φ).unit
  let S := (shortComplexFunctor _ _ j).map c
  let V := (shortComplexFunctor _ _ j).map v
  let W := (K.sc j).mapNatTrans (F := 𝟭 _) (G := E ⋙ R) η
  have hv : W ≫ R.mapShortComplex.map S = V := by
    apply ShortComplex.hom_ext
    all_goals exact (adj.homEquiv_unit _ _ _).symm.trans (h _)
  rw [(ModuleCat.extendRestrictScalarsAdj φ).homEquiv_naturality_right]
  change adj.homEquiv _ _ (adj.homEquiv _ _ |>.symm
      (ShortComplex.homologyMap W ≫ ((T.sc j).mapHomologyIso R).hom)) ≫
      R.map (ShortComplex.homologyMap S) =
    ShortComplex.homologyMap V ≫ ((L.sc j).mapHomologyIso R).hom
  rw [Equiv.apply_symm_apply, Category.assoc, ← ShortComplex.mapHomologyIso_hom_naturality,
    ← (reassoc_of% ShortComplex.homologyMap_comp), hv]

private lemma cechRestrictionPlus_adjoint {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] (U : J → X.Opens) {F : X.Modules} {G : Y.Modules}
    (α : F ⟶ (Scheme.Modules.pushforward g).obj G)
    {c : (extendComplex φ).obj ((cechNat p U F).extend intEmbedding) ⟶
      (cechNat q (pullCover g U) G).extend intEmbedding}
    (hc : IsCechTensorComparison φ p q g w U (F := F) (G := G) α c)
    (j : ℤ) :
    let K := (cechNat p U F).extend intEmbedding
    let L := (cechNat q (pullCover g U) G).extend intEmbedding
    (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _
      (comparison φ.hom K j ≫ homologyMap c j) =
    homologyMap (cechRestrictionPlus φ p q g w U (F := F) (G := G) α).hom j ≫
      ((L.sc j).mapHomologyIso (restriction φ)).hom := by
  dsimp only
  apply comparison_adjoint_of_cochain_map
  intro n
  let K := cechNat p U F
  let L := cechNat q (pullCover g U) G
  let R := restriction φ
  let adj := ModuleCat.extendRestrictScalarsAdj φ.hom
  let l := cechRestriction φ p q g w U (F := F) (G := G) α
  let v := (cechRestrictionPlus φ p q g w U (F := F) (G := G) α).hom
  change adj.homEquiv ((K.extend intEmbedding).X n) ((L.extend intEmbedding).X n)
    (c.f n) = v.f n
  by_cases hn : n < 0
  · apply (K.isZero_extend_X intEmbedding n
      ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 n).mpr hn)).eq_of_src
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_not_gt hn)
    have hm : intEmbedding.f m = (m : ℤ) := by simp [intEmbedding]
    let eK := K.extendXIso intEmbedding hm
    let eL := L.extendXIso intEmbedding hm
    apply (cancel_epi eK.inv).mp
    apply (cancel_mono (R.map eL.hom)).mp
    rw [Category.assoc, ← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left]
    have H : adj.homEquiv (K.X m) (L.X m)
      ((extension φ).map eK.inv ≫ c.f (m : ℤ) ≫ eL.hom) = l.f m := hc m
    rw [H]
    let e := mapExtendIso R L intEmbedding
    have hv : v.f (m : ℤ) = (extendMap l intEmbedding).f (m : ℤ) ≫ e.inv.f (m : ℤ) := rfl
    rw [hv, extendMap_f _ _ hm]
    simp only [Category.assoc]
    let eR := ((R.mapHomologicalComplex (.up ℕ)).obj L).extendXIso intEmbedding hm
    have he : e.hom.f (m : ℤ) ≫ eR.hom = R.map eL.hom :=
      mapExtendIso_hom_f R L intEmbedding hm
    have hmap : e.inv.f (m : ℤ) ≫ R.map eL.hom = eR.hom := by
      rw [← he, ← Category.assoc, ← HomologicalComplex.comp_f, e.inv_hom_id,
        HomologicalComplex.id_f, Category.id_comp]
    rw [hmap, Iso.inv_hom_id, Category.comp_id]
    change _ = eK.inv ≫ eK.hom ≫ l.f m
    rw [Iso.inv_hom_id_assoc]

end Cech


section CechRoof

open CategoryTheory.Category
open _root_.Specs.SchemeFoundations.ProperPerfectCohomologyModel
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionsFunctor pushforwardSectionsIso)
open _root_.Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)
open _root_.SchemeFoundations.HigherImageBaseChangeMap (derivedModelIso)
open AdvancedHomologicalAlgebra.CechToCohomology (intUnit_isIso)
open private exactUnitOnComplex localizedAugmentation unit_on_sections_replacement
  target_on_sections_replacement from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCechDerivedUnit

set_option maxHeartbeats 900000 in
/-- The normalization of the Čech comparison on the injective roof used
to define the adjoint higher direct image comparison. -/
private lemma cech_on_injective_roof {A B : CommRingCat.{u}} {X : Scheme.{u}}
    (φ : A ⟶ B) (p : X ⟶ Spec A) {J₀ : Type u} [LinearOrder J₀]
    (U : J₀ → X.Opens) (F : X.Modules) (T : BaseExtension p φ)
    (r : CechModelIso p U F) (s : CechModelIso T.structureMap (T.cover U) (T.coefficient F))
    (hn : CechModelsComputeUnit φ p U F T r s)
    (I : Model F) (J : Model (T.coefficient F)) (W : UnitModel T.projection F I J) :
    let E := sectionsFunctor (Over.mk p)
    let H := sectionsFunctor (Over.mk T.structureMap)
    let R := restriction φ
    let C := groundCech T.structureMap (T.cover U) (T.coefficient F)
    let d := cechRestrictionPlus φ p T.structureMap T.projection T.cartesian.w U
      (F := F) (G := T.coefficient F)
      ((Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F)
    let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk T.structureMap)
      φ.hom T.projection T.cartesian.w
    letI := exactUnitOnComplex R (H.mapCochainComplexPlus.obj J.complex)
    DerivedCategory.Plus.Q.map d ≫ R.rightDerivedFunctorPlusUnit.app C ≫
        R.rightDerivedFunctorPlus.map (s.hom ≫ (derivedModelIso H J).hom) ≫
        inv (R.rightDerivedFunctorPlusUnit.app (H.mapCochainComplexPlus.obj J.complex)) ≫
        DerivedCategory.Plus.Q.map (e.inv.mapCochainComplexPlus.app J.complex) ≫
        DerivedCategory.Plus.Q.map (E.mapCochainComplexPlus.map W.resolution) =
      r.hom ≫ (derivedModelIso E I).hom ≫
        DerivedCategory.Plus.Q.map (E.mapCochainComplexPlus.map W.lift) := by
  dsimp only
  let E := sectionsFunctor (Over.mk p)
  let H := sectionsFunctor (Over.mk T.structureMap)
  let P := Scheme.Modules.pushforward T.projection
  let R := restriction φ
  letI : E.Additive := inferInstanceAs ((sectionsFunctor (Over.mk p)).Additive)
  letI : H.Additive := inferInstanceAs ((sectionsFunctor (Over.mk T.structureMap)).Additive)
  let Q := DerivedCategory.Plus.Q (C := ModuleCat.{u} A)
  let ER := E.rightDerivedFunctorPlus
  let RR := R.rightDerivedFunctorPlus
  let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk T.structureMap)
    φ.hom T.projection T.cartesian.w
  let C := groundCech T.structureMap (T.cover U) (T.coefficient F)
  let d := cechRestrictionPlus φ p T.structureMap T.projection T.cartesian.w U
    (F := F) (G := T.coefficient F)
    ((Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F)
  let i₀ := derivedModelIso E I
  let j₀ := derivedModelIso H J
  let j₁ := localizedAugmentation J
  letI := intUnit_isIso P J.complex J.injective
  letI := intUnit_isIso E W.replacement W.injective
  letI := exactUnitOnComplex R (H.mapCochainComplexPlus.obj J.complex)
  let after := ER.map (P.rightDerivedFunctorPlus.map j₁.hom) ≫
    ER.map (inv (P.rightDerivedFunctorPlusUnit.app J.complex)) ≫
    ER.map (DerivedCategory.Plus.Q.map W.resolution) ≫
    inv (E.rightDerivedFunctorPlusUnit.app W.replacement)
  obtain ⟨hc, heq⟩ := hn
  letI := hc
  let N := (DerivedCategory.Plus.singleFunctor T.scheme.Modules 0).obj (T.coefficient F)
  let comp := inv ((comparisonValue H R).app N) ≫
    e.inv.rightDerivedFunctorPlus.app N ≫ (comparisonValue P E).app N
  have heq' : Q.map d ≫ R.rightDerivedFunctorPlusUnit.app C ≫ RR.map s.hom ≫ comp =
      r.hom ≫ ER.map (pullbackUnit T.projection F) := heq
  have hsource : ER.map (pullbackUnit T.projection F) ≫ after =
      i₀.hom ≫ Q.map (E.mapCochainComplexPlus.map W.lift) := by
    apply (cancel_epi i₀.inv).mp
    rw [Iso.inv_hom_id_assoc]
    have hi : i₀.inv = E.rightDerivedFunctorPlusUnit.app I.complex ≫
        ER.map (localizedAugmentation I).inv := rfl
    rw [hi]
    simpa only [after, assoc] using unit_on_sections_replacement p T.projection F W
  have htarget : R.rightDerivedFunctorPlusUnit.app (H.mapCochainComplexPlus.obj J.complex) ≫
      RR.map j₀.inv ≫ comp ≫ after =
        Q.map (e.inv.mapCochainComplexPlus.app J.complex) ≫
          Q.map (E.mapCochainComplexPlus.map W.resolution) := by
    have hj : j₀.inv = H.rightDerivedFunctorPlusUnit.app J.complex ≫
        H.rightDerivedFunctorPlus.map j₁.inv := rfl
    rw [hj]
    simpa only [after, comp, assoc] using target_on_sections_replacement φ p T.structureMap
      T.projection T.cartesian.w J.complex j₁ J.injective W.replacement W.injective W.resolution
  change Q.map d ≫ R.rightDerivedFunctorPlusUnit.app C ≫ RR.map (s.hom ≫ j₀.hom) ≫
      inv (R.rightDerivedFunctorPlusUnit.app (H.mapCochainComplexPlus.obj J.complex)) ≫
      Q.map (e.inv.mapCochainComplexPlus.app J.complex) ≫
      Q.map (E.mapCochainComplexPlus.map W.resolution) =
    r.hom ≫ i₀.hom ≫ Q.map (E.mapCochainComplexPlus.map W.lift)
  rw [← htarget, IsIso.inv_hom_id_assoc, ← RR.map_comp_assoc, assoc, j₀.hom_inv_id]
  have hs : s.hom ≫ 𝟙 _ = s.hom := Category.comp_id _
  erw [hs]
  have hd := congrArg (· ≫ after) heq'
  simpa only [assoc, hsource] using hd

end CechRoof

section ExactDerivedHomology

open CategoryTheory.Category
open _root_.SchemeFoundations.HigherImageBaseChangeMap (edge_on_model_homology)
open private exactUnitOnComplex from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCechDerivedUnit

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

private lemma exact_derived_homology_naturality {A B : Type*}
    [Category* A] [Category* B] [Abelian A] [Abelian B] [EnoughInjectives A]
    (R : A ⥤ B) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    {C D : CochainComplex.Plus A} (f : DerivedCategory.Plus.Q.obj C ⟶ DerivedCategory.Plus.Q.obj D)
    (n : ℤ) :
    let H := DerivedCategory.Plus.homologyFunctor A n
    let H' := DerivedCategory.Plus.homologyFunctor B n
    let K := R.mapCochainComplexPlus
    let e := localizedHomology A n
    let e' := localizedHomology B n
    let j (C : CochainComplex.Plus A) := (C.obj.sc n).mapHomologyIso R
    letI := exactUnitOnComplex R D
    e'.inv.app (K.obj C) ≫
        H'.map (R.rightDerivedFunctorPlusUnit.app C ≫ R.rightDerivedFunctorPlus.map f ≫
          inv (R.rightDerivedFunctorPlusUnit.app D)) ≫ e'.hom.app (K.obj D) ≫ (j D).hom =
      (j C).hom ≫ R.map (e.inv.app C ≫ H.map f ≫ e.hom.app D) := by
  dsimp only
  let H := DerivedCategory.Plus.homologyFunctor A n
  let H' := DerivedCategory.Plus.homologyFunctor B n
  let K := R.mapCochainComplexPlus
  let R' := R.rightDerivedFunctorPlus
  let η := R.rightDerivedFunctorPlusUnit
  let e := localizedHomology A n
  let e' := localizedHomology B n
  let j (C : CochainComplex.Plus A) := (C.obj.sc n).mapHomologyIso R
  let ε := edge R n
  letI := exactUnitOnComplex R D
  have h (C : CochainComplex.Plus A) :
      e'.inv.app (K.obj C) ≫ H'.map (η.app C) ≫
        ε.app (DerivedCategory.Plus.Q.obj C) ≫ R.map (e.hom.app C) = (j C).hom :=
    (edge_on_model_homology R n C).trans (compareHomology_eq_mapHomologyIso R _)
  change e'.inv.app (K.obj C) ≫ H'.map (η.app C ≫ R'.map f ≫ inv (η.app D)) ≫
      e'.hom.app (K.obj D) ≫ (j D).hom =
    (j C).hom ≫ R.map (e.inv.app C ≫ H.map f ≫ e.hom.app D)
  rw [← h C, ← h D]
  have hη : H'.map (inv (η.app D)) ≫ H'.map (η.app D) = 𝟙 _ := by
    rw [← H'.map_comp, IsIso.inv_hom_id, H'.map_id]
  have he : R.map (e.hom.app C) ≫ R.map (e.inv.app C) = 𝟙 _ := by
    rw [← R.map_comp, Iso.hom_inv_id_app, R.map_id]
  simp only [H'.map_comp, R.map_comp, assoc, Iso.hom_inv_id_app_assoc,
    reassoc_of% hη, reassoc_of% he]
  have hn := ε.naturality f
  change H'.map (R'.map f) ≫ ε.app (DerivedCategory.Plus.Q.obj D) =
    ε.app (DerivedCategory.Plus.Q.obj C) ≫ R.map (H.map f) at hn
  rw [reassoc_of% hn]

end ExactDerivedHomology

section CechHomology

open CategoryTheory.Category
open _root_.Specs.SchemeFoundations.ProperPerfectCohomologyModel
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionsFunctor pushforwardSectionsIso)
open _root_.SchemeFoundations.HigherImageBaseChangeMap (derivedModelIso)
open private exactUnitOnComplex from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCechDerivedUnit

private lemma homologyOnModels_comp {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    {I J K : CochainComplex.Plus C} (f : DerivedCategory.Plus.Q.obj I ⟶
      DerivedCategory.Plus.Q.obj J) (g : DerivedCategory.Plus.Q.obj J ⟶
      DerivedCategory.Plus.Q.obj K) (n : ℤ) :
    homologyOnModels (f ≫ g) n = homologyOnModels f n ≫ homologyOnModels g n := by
  simp only [homologyOnModels, Functor.map_comp, assoc, Iso.hom_inv_id_app_assoc]

private lemma homologyOnModels_Q_map {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    {I J : CochainComplex.Plus C} (f : I ⟶ J) (n : ℤ) :
    homologyOnModels (DerivedCategory.Plus.Q.map f) n = homologyMap f.hom n := by
  have h := (localizedHomology C n).hom.naturality f
  change (DerivedCategory.Plus.homologyFunctor C n).map (DerivedCategory.Plus.Q.map f) ≫
      (localizedHomology C n).hom.app J =
    (localizedHomology C n).hom.app I ≫ homologyMap f.hom n at h
  rw [homologyOnModels, h, Iso.inv_hom_id_app_assoc]

set_option maxHeartbeats 800000 in
/-- The comparison computed from the Čech complexes gives the same map
on cohomology as the canonical unit roof after applying global sections. -/
theorem cech_homology_on_injective_roof {A B : CommRingCat.{u}} {X : Scheme.{u}}
    (φ : A ⟶ B) (p : X ⟶ Spec A) {J₀ : Type u} [LinearOrder J₀]
    (U : J₀ → X.Opens) (F : X.Modules) (T : BaseExtension p φ)
    (r : CechModelIso p U F) (s : CechModelIso T.structureMap (T.cover U) (T.coefficient F))
    (hn : CechModelsComputeUnit φ p U F T r s)
    {c : (extendComplex φ).obj (groundCech p U F).obj ⟶
      (groundCech T.structureMap (T.cover U) (T.coefficient F)).obj}
    (hc : IsCechTensorComparison φ p T.structureMap T.projection T.cartesian.w U
      (F := F) (G := T.coefficient F)
      ((Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F) c)
    (I : Model F) (J : Model (T.coefficient F)) (W : UnitModel T.projection F I J)
    (n : ℤ) :
    let E := sectionsFunctor (Over.mk p)
    let H := sectionsFunctor (Over.mk T.structureMap)
    let R := restriction φ
    let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk T.structureMap)
      φ.hom T.projection T.cartesian.w
    let K := (groundCech p U F).obj
    let L := (H.mapCochainComplexPlus.obj J.complex).obj
    (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _
        (comparison φ.hom K n ≫ homologyMap c n) ≫
      R.map (homologyOnModels (s.hom ≫ (derivedModelIso H J).hom) n) ≫
      ((L.sc n).mapHomologyIso R).inv ≫
      homologyMap (e.inv.mapCochainComplexPlus.app J.complex).hom n ≫
      homologyMap (E.mapCochainComplexPlus.map W.resolution).hom n =
    homologyOnModels (r.hom ≫ (derivedModelIso E I).hom) n ≫
      homologyMap (E.mapCochainComplexPlus.map W.lift).hom n := by
  dsimp only
  let E := sectionsFunctor (Over.mk p)
  let H := sectionsFunctor (Over.mk T.structureMap)
  let R := restriction φ
  letI : E.Additive := inferInstanceAs ((sectionsFunctor (Over.mk p)).Additive)
  letI : H.Additive := inferInstanceAs ((sectionsFunctor (Over.mk T.structureMap)).Additive)
  let C := groundCech T.structureMap (T.cover U) (T.coefficient F)
  let D := H.mapCochainComplexPlus.obj J.complex
  let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk T.structureMap)
    φ.hom T.projection T.cartesian.w
  let α := (Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F
  let d := cechRestrictionPlus φ p T.structureMap T.projection T.cartesian.w U
    (F := F) (G := T.coefficient F) α
  let j := s.hom ≫ (derivedModelIso H J).hom
  let i := r.hom ≫ (derivedModelIso E I).hom
  letI := exactUnitOnComplex R D
  let v := R.rightDerivedFunctorPlusUnit.app C ≫ R.rightDerivedFunctorPlus.map j ≫
      inv (R.rightDerivedFunctorPlusUnit.app D)
  have ha : homologyOnModels v n ≫ ((D.obj.sc n).mapHomologyIso R).hom =
      ((C.obj.sc n).mapHomologyIso R).hom ≫ R.map (homologyOnModels j n) :=
    exact_derived_homology_naturality R j n
  have he : homologyOnModels v n = ((C.obj.sc n).mapHomologyIso R).hom ≫
      R.map (homologyOnModels j n) ≫ ((D.obj.sc n).mapHomologyIso R).inv := by
    apply (cancel_mono ((D.obj.sc n).mapHomologyIso R).hom).mp
    simpa only [assoc, Iso.inv_hom_id, comp_id] using ha
  have hh := cech_on_injective_roof φ p U F T r s hn I J W
  dsimp only at hh
  have hh' : DerivedCategory.Plus.Q.map d ≫ v ≫
     DerivedCategory.Plus.Q.map (e.inv.mapCochainComplexPlus.app J.complex) ≫
     DerivedCategory.Plus.Q.map (E.mapCochainComplexPlus.map W.resolution) =
     i ≫ DerivedCategory.Plus.Q.map (E.mapCochainComplexPlus.map W.lift) := by
    simpa only [v, i, j, assoc] using hh
  have h := congrArg (fun z => homologyOnModels z n) hh'
  simp only [homologyOnModels_comp, homologyOnModels_Q_map, he, assoc] at h
  rw [cechRestrictionPlus_adjoint _ _ _ _ _ _ _ hc]
  exact h

end CechHomology


end SchemeFoundations.PointwiseCechScalarUnitRoof
