import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AmbientProjectiveSingleTwistPairing
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CechEvaluationComposition
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.SheafCohomologyOriginalCoefficients
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory Category CategoryTheory.Limits Opposite HomologicalComplex
open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.AmbientProjectiveSingleTwistPairing

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option pp.maxSteps 1800

/-- Cohomology in degree `i` detects maps into an injective object in degree `i`. -/
private theorem injectiveStalkHom {C : Type*} [Category* C] [Abelian C]
    (X : DerivedCategory C) (I : C) [Injective I] (i : ℤ) :
    let L := (CochainComplex.singleFunctor C i).obj I
    Function.Bijective
      (fun f : X ⟶ DerivedCategory.Q.obj L =>
        (DerivedCategory.homologyFunctor C i).map f ≫
          (DerivedCategory.homologyFunctorFactors C i).hom.app L ≫
          (singleObjHomologySelfIso (.up ℤ) i I).hom) := by
  dsimp only
  let Q : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
  let H := DerivedCategory.homologyFunctor C i
  let K := Q.objPreimage X
  let e : Q.obj K ≅ X := Q.objObjPreimageIso X
  let L := (CochainComplex.singleFunctor C i).obj I
  let c := ComplexShape.up ℤ
  let E := DerivedCategory.homologyFunctorFactors C i
  let A := singleObjHomologySelfIso c i I
  let B := singleObjOpcyclesSelfIso c i I
  have h (g : K ⟶ L) :
      H.map (e.inv ≫ Q.map g) ≫
          E.hom.app L ≫ A.hom =
        H.map e.inv ≫ E.hom.app K ≫ K.homologyι i ≫ opcyclesMap g i ≫ B.inv := by
    rw [Functor.map_comp, Category.assoc, ← Category.assoc (H.map (Q.map g)),
      DerivedCategory.homologyFunctorFactors_hom_naturality, Category.assoc,
      ← homologyι_singleObjOpcyclesSelfIso_inv, ← homologyι_naturality_assoc]
  have rep (f : X ⟶ Q.obj L) :
      ∃ g : K ⟶ L, f = e.inv ≫ Q.map g := by
    obtain ⟨Y, _, a, s, hs, hf⟩ :=
      DerivedCategory.left_fac_of_isStrictlyGE (e.hom ≫ f) i
    letI : IsIso (Q.map s) := hs
    letI : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mp hs
    letI : IsSplitMono s := CochainComplex.isSplitMono_from_singleFunctor_obj_of_injective s
    have hinv : inv (Q.map s) = Q.map (retraction s) := by
      rw [← cancel_epi (Q.map s), IsIso.hom_inv_id, ← Q.map_comp, IsSplitMono.id, Q.map_id]
    refine ⟨a ≫ retraction s, ?_⟩
    rw [← cancel_epi e.hom, Q.map_comp, Iso.hom_inv_id_assoc, hf, hinv]
  constructor
  · intro f g hfg
    obtain ⟨a, rfl⟩ := rep f
    obtain ⟨b, rfl⟩ := rep g
    have hab : K.homologyι i ≫ (opcyclesMap a i ≫ B.inv - opcyclesMap b i ≫ B.inv) = 0 := by
      dsimp only at hfg
      rw [h, h] at hfg
      rw [Preadditive.comp_sub, sub_eq_zero]
      exact (cancel_epi (E.hom.app K)).mp ((cancel_epi (H.map e.inv)).mp hfg)
    let D := K.fromOpcycles i (i + 1)
    have hex : (ShortComplex.mk (K.homologyι i) D (by simp [D])).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (K.homologyIsKernel i (i + 1) (by simp))
    let d := hex.descToInjective _ hab
    let dh (j l : ℤ) : K.X j ⟶ L.X l :=
      if hj : j = i + 1 then if hl : l = i then
        eqToHom (congrArg K.X hj) ≫ d ≫ (singleObjXSelf c i I).inv ≫
          eqToHom (congrArg L.X hl.symm)
      else 0 else 0
    have hnull : a - b = Homotopy.nullHomotopicMap dh := by
      apply to_single_hom_ext
      rw [Homotopy.nullHomotopicMap_f (by change i - 1 + 1 = i; omega : c.Rel (i - 1) i)
        (by rfl : c.Rel i (i + 1))]
      have hz : L.d (i - 1) i = 0 :=
        (isZero_single_obj_X c i I (i - 1) (by omega : i - 1 ≠ i)).eq_of_src _ _
      rw [hz, comp_zero, add_zero]
      have eq₁ (g : K ⟶ L) :
          K.pOpcycles i ≫ opcyclesMap g i ≫ B.inv =
            g.f i ≫ (singleObjXSelf c i I).hom := by
        rw [p_opcyclesMap_assoc, pOpcycles_singleObjOpcyclesSelfIso_inv]
      apply (cancel_mono (singleObjXSelf c i I).hom).mp
      simp only [dh, dite_eq_left, eqToHom_refl, Category.comp_id, Category.id_comp,
        sub_f_apply, Preadditive.sub_comp, Category.assoc, Iso.inv_hom_id]
      rw [← eq₁ a, ← eq₁ b, ← Preadditive.comp_sub, ← hex.comp_descToInjective _ hab,
        ← Category.assoc, p_fromOpcycles]
    have heq : e.inv ≫ Q.map (a - b) = 0 := by
      have hz (j l : ℤ) (hj : ¬c.Rel l j) : dh j l = 0 := by
        by_cases h₁ : j = i + 1
        · by_cases h₂ : l = i
          · subst j; subst l; exact (hj rfl).elim
          · simp [dh, h₁, h₂]
        · simp [dh, h₁]
      rw [hnull, DerivedCategory.Q_map_eq_of_homotopy C (Homotopy.nullHomotopy dh hz)]
      simp [Q]
    simpa [Functor.map_sub, Preadditive.comp_sub, sub_eq_zero] using heq
  · intro f
    let l : K.homology i ⟶ I := E.inv.app K ≫ H.map e.hom ≫ f
    let d := Injective.factorThru l (K.homologyι i)
    let g : K ⟶ L := mkHomToSingle (K.pOpcycles i ≫ d)
      (fun j hj => by simp)
    refine ⟨e.inv ≫ Q.map g, ?_⟩
    have hg : opcyclesMap g i ≫ B.inv = d := by
      rw [← cancel_epi (K.pOpcycles i), p_opcyclesMap_assoc,
        pOpcycles_singleObjOpcyclesSelfIso_inv, mkHomToSingle_f, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    dsimp only
    rw [h, hg, Injective.comp_factorThru]
    simp [l]


private theorem fieldModuleInjective (k : Type u) [Field k] (V : ModuleCat.{u} k) :
    Injective V where
  factors g f hf := by
    obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective f.hom
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
    refine ⟨ModuleCat.ofHom (g.hom.comp l), ?_⟩
    apply ModuleCat.hom_ext
    change (g.hom.comp l).comp f.hom = g.hom
    rw [LinearMap.comp_assoc, hl, LinearMap.comp_id]

private def shiftScalarIso (k : Type u) [Field k] (r : ℤ) :
    ((DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k))⟦r⟧ ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} k) (-r)).obj
        (ModuleCat.of k k)) :=
  ((DerivedCategory.singleFunctors (ModuleCat.{u} k)).shiftIso r (-r) 0 (by omega)).app _ ≪≫
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} k) (-r)).app _

private theorem cohomologyDetectsScalar (k : Type u) [Field k]
    (X : DerivedCategory (ModuleCat.{u} k)) (r : ℤ) :
    Function.Bijective
      (fun f : X ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj
        (ModuleCat.of k k))⟦r⟧ =>
        (DerivedCategory.homologyFunctor _ (-r)).map f) := by
  let I := ModuleCat.of k k
  letI : Injective I := fieldModuleInjective k I
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} k) (-r)
  let e := shiftScalarIso k r
  let L := (CochainComplex.singleFunctor (ModuleCat.{u} k) (-r)).obj I
  let j := (H.mapIso e) ≪≫ (DerivedCategory.homologyFunctorFactors _ (-r)).app L ≪≫
    singleObjHomologySelfIso (.up ℤ) (-r) I
  let src := Iso.homCongr (Iso.refl X) e
  let tgt := Iso.homCongr (Iso.refl (H.obj X)) j
  apply (Function.Bijective.of_comp_iff' tgt.bijective _).mp
  convert (injectiveStalkHom X I (-r)).comp src.bijective using 1
  funext f
  simp only [Function.comp_apply, tgt, src, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    j, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rfl

section ShiftedTrace

variable {C : Type*} [Category* C] [HasShift C ℤ]
variable {k : Type u} [Field k]

private abbrev vectorCohomology := DerivedCategory.homologyFunctor (ModuleCat.{u} k) 0

/-- Reduce a shifted trace to the induced map on the complementary cohomology groups. -/
private theorem shiftedTrace_bijective
    (R : C ⥤ DerivedCategory (ModuleCat.{u} k)) [R.CommShift ℤ]
    (X Y : C) (n r : ℤ)
    (t : R.obj (Y⟦n⟧) ⟶ (DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj
      (ModuleCat.of k k)) [IsIso t]
    (h : Function.Bijective
      (fun b : X ⟶ Y⟦n + r⟧ => (R ⋙ vectorCohomology).shiftMap b (-r) n (by omega))) :
    Function.Bijective (fun b : X ⟶ (Y⟦n⟧)⟦r⟧ =>
      R.map b ≫ (R.commShiftIso r).hom.app (Y⟦n⟧) ≫ (shiftFunctor _ r).map t) := by
  let H := vectorCohomology (k := k)
  let F := R ⋙ H
  let S := (DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)
  let Z := Y⟦n⟧
  let a : Y⟦n + r⟧ ≅ Z⟦r⟧ := (shiftFunctorAdd' C n r (n + r) rfl).app Y
  let src := Iso.homCongr (Iso.refl X) a.symm
  let t₀ := asIso (H.map t)
  let s₁ := (F.shiftIso n 0 n (add_zero n)).app Y
  let s₂ := (H.shiftIso r (-r) 0 (by omega)).app S
  let dst := Iso.homCongr (Iso.refl ((F.shift (-r)).obj X)) (s₁.symm ≪≫ t₀ ≪≫ s₂.symm)
  let mapTrace := fun b : X ⟶ Z⟦r⟧ =>
    R.map b ≫ (R.commShiftIso r).hom.app Z ≫ (shiftFunctor _ r).map t
  change Function.Bijective mapTrace
  apply (Function.Bijective.of_comp_iff' (cohomologyDetectsScalar k (R.obj X) r) _).mp
  change Function.Bijective (fun b : X ⟶ Z⟦r⟧ => (H.shift (-r)).map (mapTrace b))
  have hfull : Function.Bijective (fun b : X ⟶ Z⟦r⟧ =>
      dst (F.shiftMap (src b) (-r) n (by omega))) := dst.bijective.comp (h.comp src.bijective)
  suffices heq : (fun b : X ⟶ Z⟦r⟧ => (H.shift (-r)).map (mapTrace b)) =
      (fun b => dst (F.shiftMap (src b) (-r) n (by omega))) by
    rw [heq]
    exact hfull
  funext b
  change (H.shift (-r)).map (mapTrace b) = dst (F.shiftMap (src b) (-r) n (by omega))
  have hsrc : src b = b ≫ a.inv := by simp [src, Iso.homCongr_apply]
  have hcoh : F.shiftMap (src b) (-r) n (by omega) =
      F.shiftMap b (-r) 0 (by omega) ≫ s₁.hom := by
    rw [hsrc]
    have ha := F.shiftIso_hom_app_comp r n (n + r) rfl (-r) 0 n
      (by omega) (add_zero n) Y
    simp only [Functor.shiftMap, Functor.map_comp, Category.assoc]
    apply congrArg ((F.shift (-r)).map b ≫ ·)
    exact ha.symm
  rw [hcoh]
  simp only [dst, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  apply (cancel_mono s₂.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (H.shift (-r)).map (mapTrace b) ≫
      (H.shiftIso r (-r) 0 (by omega)).hom.app S =
    F.shiftMap b (-r) 0 (by omega) ≫ H.map t
  rw [show mapTrace b =
    (R.map b ≫ (R.commShiftIso r).hom.app Z) ≫ (shiftFunctor _ r).map t by
      simp [mapTrace, Category.assoc]]
  change H.shiftMap ((R.map b ≫ (R.commShiftIso r).hom.app Z) ≫
    (shiftFunctor _ r).map t) (-r) 0 (by omega) = _
  rw [H.shiftMap_comp]
  simp [Functor.shiftMap, Functor.shiftIso, F, Category.assoc]
  rfl

end ShiftedTrace

section ResolutionEvaluation

open Specs.AdvancedHomologicalAlgebra.ClassicalDerivedValues (rightValue rightDegreeZeroUnit)
open Specs.AdvancedHomologicalAlgebra.SheafCohomology (resolutionModelMap)
open AdvancedHomologicalAlgebra.SheafCohomology (rightDegreeZeroUnit_stalk)
open private shiftMap_comp_functor plus_shiftMap_Q shiftedMap_Qplus complexShiftInPlus
  complexShiftInPlus_map
  from MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.SheafCohomologyOriginalCoefficients

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives C]

private lemma shiftMap_assoc {B₁ B₂ B₃ B₄ : Type*}
    [Category* B₁] [Category* B₂] [Category* B₃] [Category* B₄]
    [HasShift B₁ ℤ] [HasShift B₂ ℤ] [HasShift B₃ ℤ]
    (R : B₁ ⥤ B₂) (J : B₂ ⥤ B₃) [R.CommShift ℤ] [J.CommShift ℤ]
    (H : B₃ ⥤ B₄) [H.ShiftSequence ℤ]
    {X Y : B₁} {j i k : ℤ} (f : ShiftedHom X Y j) (h : j + i = k) :
    ((R ⋙ J) ⋙ H).shiftMap f i k h = (R ⋙ (J ⋙ H)).shiftMap f i k h := by
  rw [shiftMap_comp_functor, shiftMap_comp_functor R, shiftMap_comp_functor J, ShiftedHom.comp_map]

omit [EnoughInjectives C] in
private lemma mapComplexShiftInPlus (G : C ⥤ D) [G.Additive]
    {K L : CochainComplex.Plus C} {n : ℤ} (f : ShiftedHom K L n) :
    (f.map G.mapCochainComplexPlus).map (CochainComplex.Plus.ι D) =
      (f.map (CochainComplex.Plus.ι C)).map (G.mapHomologicalComplex (.up ℤ)) := by
  rw [← ShiftedHom.comp_map, ← ShiftedHom.comp_map]
  simpa [Functor.mapCochainComplexPlusCompι, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    Functor.map_id, Category.comp_id] using
    (ShiftedHom.map_naturality_1 f G.mapCochainComplexPlusCompι)

/-- Evaluate a localized numerator using the actual unit of derived sections. -/
private theorem resolutionNumerator_evaluation (G : C ⥤ D) [G.Additive]
    {P N : C} {I : CochainComplex C ℤ} [I.IsStrictlyGE 0]
    (ι : (CochainComplex.singleFunctor C 0).obj N ⟶ I) (hi : QuasiIso ι)
    (n : ℕ) (f : (CochainComplex.singleFunctor C 0).obj P ⟶ I⟦(n : ℤ)⟧)
    (b : (DerivedCategory.Plus.singleFunctor C 0).obj P ⟶
      ((DerivedCategory.Plus.singleFunctor C 0).obj N)⟦(n : ℤ)⟧)
    (hb : ShiftedHom.map b DerivedCategory.Plus.ι ≫
        (shiftFunctor _ (n : ℤ)).map (DerivedCategory.Q.map ι) =
      ShiftedHom.map f DerivedCategory.Q) :
    let T := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0
    let S := (CochainComplex.singleFunctor D 0).obj (G.obj P)
    let J := (G.mapHomologicalComplex (.up ℤ)).obj I
    let f' : S ⟶ J⟦(n : ℤ)⟧ :=
      (singleMapHomologicalComplex G (.up ℤ) 0).inv.app P ≫
        ShiftedHom.map f (G.mapHomologicalComplex (.up ℤ))
    (rightDegreeZeroUnit G).app P ≫ T.shiftMap b 0 (n : ℤ) (add_zero _) =
      (singleObjHomologySelfIso (.up ℤ) 0 (G.obj P)).inv ≫
        (homologyFunctor D (.up ℤ) 0).shiftMap f' 0 (n : ℤ) (add_zero _) ≫
        resolutionModelMap G ι hi n := by
  dsimp only
  let K : CochainComplex.Plus C := ⟨I, 0, inferInstance⟩
  let L (M : C) : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C 0).obj M, 0, inferInstance⟩
  let S : CochainComplex.Plus D := ⟨(CochainComplex.singleFunctor D 0).obj (G.obj P), 0, inferInstance⟩
  let a : L N ⟶ K := ObjectProperty.homMk ι
  let g : ShiftedHom (L P) K (n : ℤ) := complexShiftInPlus f
  let J := G.mapCochainComplexPlus
  let R := G.rightDerivedFunctorPlus
  let η := G.rightDerivedFunctorPlusUnit
  let QA := DerivedCategory.Plus.Q (C := C)
  let QB := DerivedCategory.Plus.Q (C := D)
  let H₀ := DerivedCategory.Plus.homologyFunctor D 0
  let Hₙ := DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  let β := DerivedCategory.homologyFunctorFactors D
  let c := singleObjHomologySelfIso (.up ℤ) 0 (G.obj P)
  let u : S ⟶ J.obj (L P) :=
    ObjectProperty.homMk ((singleMapHomologicalComplex G (.up ℤ) 0).inv.app P)
  letI : IsIso (QA.map a) := Localization.inverts QA (CochainComplex.Plus.quasiIso C) a hi
  have hmodel : resolutionModelMap G ι hi n =
      (β (n : ℤ)).inv.app (J.obj K).obj ≫ Hₙ.map
        (η.app K ≫ R.map (inv (QA.map a))) := rfl
  have hunit : (rightDegreeZeroUnit G).app P =
      c.inv ≫ (β 0).inv.app S.obj ≫ H₀.map (QB.map u) ≫ H₀.map (η.app (L P)) := by
    rw [rightDegreeZeroUnit_stalk]
    have hh : resolutionModelMap G (𝟙 (L P).obj) (by infer_instance) 0 =
        (β 0).inv.app (J.obj (L P)).obj ≫ H₀.map (η.app (L P)) := by
      change (β 0).inv.app (J.obj (L P)).obj ≫ H₀.map
        (η.app (L P) ≫ R.map (inv (QA.map (𝟙 (L P))))) = _
      have hi' : inv (QA.map (𝟙 (L P))) = 𝟙 (QA.obj (L P)) := by
        rw [← Functor.map_inv, IsIso.inv_id, QA.map_id]
      rw [hi', R.map_id]
      erw [Category.comp_id]
    rw [hh]
    have hu := (β 0).inv.naturality u.hom
    change homologyMap u.hom 0 ≫ (β 0).inv.app (J.obj (L P)).obj =
      (β 0).inv.app S.obj ≫ H₀.map (QB.map u) at hu
    change (c.inv ≫ homologyMap u.hom 0) ≫
      (β 0).inv.app (J.obj (L P)).obj ≫ H₀.map (η.app (L P)) = _
    simp only [Category.assoc, reassoc_of% hu]
  have hbPlus : b ≫ (shiftFunctor _ (n : ℤ)).map (QA.map a) = g.map QA := by
    apply DerivedCategory.Plus.ι.map_injective
    apply (cancel_mono ((DerivedCategory.Plus.ι.commShiftIso (n : ℤ)).hom.app (QA.obj K))).mp
    change ShiftedHom.map (b ≫ (shiftFunctor _ (n : ℤ)).map (QA.map a)) DerivedCategory.Plus.ι =
      ShiftedHom.map (g.map QA) DerivedCategory.Plus.ι
    rw [shiftedMap_Qplus, complexShiftInPlus_map]
    rw [← ShiftedHom.comp_mk₀ b (0 : ℤ) rfl, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
      ShiftedHom.comp_mk₀]
    exact hb
  have hb' : b = g.map QA ≫ (shiftFunctor _ (n : ℤ)).map (inv (QA.map a)) := by
    apply (cancel_mono ((shiftFunctor _ (n : ℤ)).map (QA.map a))).mp
    rw [Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id,
      (shiftFunctor (DerivedCategory.Plus C) (n : ℤ)).map_id, Category.comp_id]
    exact hbPlus
  have hnat := congrArg (fun t : ShiftedHom (QB.obj (J.obj (L P))) (R.obj (QA.obj K)) (n : ℤ) =>
    H₀.shiftMap t 0 (n : ℤ) (add_zero _)) (ShiftedHom.map_naturality g η)
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, Functor.shiftMap_comp, Functor.shiftMap_comp',
    ShiftedHom.comp_map, ShiftedHom.comp_map] at hnat
  change H₀.shiftMap ((g.map J).map QB) 0 (n : ℤ) (add_zero _) ≫ Hₙ.map (η.app K) =
    H₀.map (η.app (L P)) ≫ H₀.shiftMap ((g.map QA).map R) 0 (n : ℤ) (add_zero _) at hnat
  have hq : (R ⋙ H₀).shiftMap b 0 (n : ℤ) (add_zero _) =
      H₀.shiftMap ((g.map QA).map R) 0 (n : ℤ) (add_zero _) ≫
        Hₙ.map (R.map (inv (QA.map a))) := by
    rw [hb', shiftMap_comp_functor, ← ShiftedHom.comp_mk₀ (g.map QA) (0 : ℤ) rfl,
      ShiftedHom.map_comp, ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀, Functor.shiftMap_comp]
    rfl
  have hc : H₀.map (QB.map u) ≫ H₀.shiftMap ((g.map J).map QB) 0 (n : ℤ) (add_zero _) =
      H₀.shiftMap (ShiftedHom.map (u ≫ g.map J : ShiftedHom S (J.obj K) (n : ℤ)) QB)
        0 (n : ℤ) (add_zero _) := by
    rw [← ShiftedHom.mk₀_comp (0 : ℤ) rfl u, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
      ShiftedHom.mk₀_comp, Functor.shiftMap_comp']
    rfl
  have hf : ShiftedHom.map (u ≫ g.map J : ShiftedHom S (J.obj K) (n : ℤ)) (CochainComplex.Plus.ι D) =
      u.hom ≫ ShiftedHom.map f (G.mapHomologicalComplex (.up ℤ)) := by
    rw [← ShiftedHom.mk₀_comp (0 : ℤ) rfl u, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
      ShiftedHom.mk₀_comp, mapComplexShiftInPlus, complexShiftInPlus_map]
    rfl
  change (rightDegreeZeroUnit G).app P ≫ (R ⋙ H₀).shiftMap b 0 (n : ℤ) (add_zero _) = _
  rw [hunit, hq, hmodel]
  simp only [Category.assoc]
  rw [← reassoc_of% hnat, reassoc_of% hc, plus_shiftMap_Q _ (add_zero _), hf]
  simp only [β, Category.assoc, Iso.inv_hom_id_app_assoc, Functor.map_comp]
  rfl


omit [EnoughInjectives C] in
private theorem chainNumerator_evaluation {k : Type*} [CommRing k]
    (G : C ⥤ ModuleCat k) [G.Additive]
    {P : C} {I : CochainComplex C ℤ} (n : ℕ)
    (f : (CochainComplex.singleFunctor C 0).obj P ⟶ I⟦(n : ℤ)⟧) (s : G.obj P)
    (w : ((G.mapHomologicalComplex (.up ℤ)).obj I).cycles (n : ℤ))
    (hw : ((G.mapHomologicalComplex (.up ℤ)).obj I).iCycles _ w =
      G.map ((singleObjXSelf (.up ℤ) 0 P).inv ≫ f.f 0 ≫
        (I.shiftFunctorObjXIso (n : ℤ) 0 (n : ℤ) (zero_add _).symm).hom) s) :
    let S := (CochainComplex.singleFunctor (ModuleCat k) 0).obj (G.obj P)
    let J := (G.mapHomologicalComplex (.up ℤ)).obj I
    let f' : S ⟶ J⟦(n : ℤ)⟧ :=
      (singleMapHomologicalComplex G (.up ℤ) 0).inv.app P ≫
        ShiftedHom.map f (G.mapHomologicalComplex (.up ℤ))
    (homologyFunctor _ (.up ℤ) 0).shiftMap f' 0 (n : ℤ) (add_zero _)
      ((singleObjHomologySelfIso (.up ℤ) 0 (G.obj P)).inv s) = J.homologyπ (n : ℤ) w := by
  dsimp only
  let D := ModuleCat k
  let S := (CochainComplex.singleFunctor D 0).obj (G.obj P)
  let J := (G.mapHomologicalComplex (.up ℤ)).obj I
  let f' : S ⟶ J⟦(n : ℤ)⟧ :=
    (singleMapHomologicalComplex G (.up ℤ) 0).inv.app P ≫
      ShiftedHom.map f (G.mapHomologicalComplex (.up ℤ))
  let d := (CochainComplex.shiftShortComplexFunctorIso D (n : ℤ) 0 (n : ℤ) (add_zero _)).hom.app J
  let z : S.cycles 0 := (singleObjCyclesSelfIso (.up ℤ) 0 (G.obj P)).inv s
  have hz : S.homologyπ 0 z = (singleObjHomologySelfIso (.up ℤ) 0 (G.obj P)).inv s :=
    congr($(singleObjCyclesSelfIso_inv_homologyπ (.up ℤ) 0 (G.obj P)) s)
  have heval : ShortComplex.cyclesMap d (cyclesMap f' 0 z) = w := by
    apply (ModuleCat.mono_iff_injective (J.iCycles (n : ℤ))).mp inferInstance
    have h₁ := congr($(ShortComplex.cyclesMap_i d) (cyclesMap f' 0 z))
    have h₂ := congr($(cyclesMap_i f' 0) z)
    have h₃ := congr($(singleObjCyclesSelfIso_inv_iCycles (.up ℤ) 0 (G.obj P)) s)
    change J.iCycles (n : ℤ) (ShortComplex.cyclesMap d (cyclesMap f' 0 z)) =
      d.τ₂ ((J⟦(n : ℤ)⟧).iCycles 0 (cyclesMap f' 0 z)) at h₁
    change (J⟦(n : ℤ)⟧).iCycles 0 (cyclesMap f' 0 z) = f'.f 0 (S.iCycles 0 z) at h₂
    change S.iCycles 0 z = (singleObjXSelf (.up ℤ) 0 (G.obj P)).inv s at h₃
    rw [h₁, h₂, h₃, hw]
    have hf : (singleObjXSelf (.up ℤ) 0 (G.obj P)).inv ≫ f'.f 0 ≫ d.τ₂ =
        G.map ((singleObjXSelf (.up ℤ) 0 P).inv ≫ f.f 0 ≫
          (I.shiftFunctorObjXIso (n : ℤ) 0 (n : ℤ) (zero_add _).symm).hom) := by
      simp only [f', d, ShiftedHom.map, comp_f, singleMapHomologicalComplex_inv_app_self,
        Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
        CochainComplex.shiftShortComplexFunctorIso_hom_app_τ₂, Functor.map_comp, Category.assoc]
      simp [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq, J, eqToHom_map]
    exact congr($(hf) s)
  rw [← hz]
  change ShortComplex.homologyMap d (homologyMap f' 0 (S.homologyπ 0 z)) =
    J.homologyπ (n : ℤ) w
  have h₁ := congr($(homologyπ_naturality f' 0) z)
  have h₂ := congr($(ShortComplex.homologyπ_naturality d) (cyclesMap f' 0 z))
  change homologyMap f' 0 (S.homologyπ 0 z) = (J⟦(n : ℤ)⟧).homologyπ 0 (cyclesMap f' 0 z) at h₁
  change ShortComplex.homologyMap d ((J⟦(n : ℤ)⟧).homologyπ 0 (cyclesMap f' 0 z)) =
    J.homologyπ (n : ℤ) (ShortComplex.cyclesMap d (cyclesMap f' 0 z)) at h₂
  rw [h₁, h₂, heval]

end ResolutionEvaluation

section Multiplication

open LineBundleSpecs
open FiniteLocallyFreeDualTensorSpecs
open Specs.SchemeFoundations.OrderedCechRoofComparison (LocalCoefficients)
open SchemeFoundations.OrderedCechRoofComparison (internalHomCoefficients)
open private tensorHomEquiv tensorHomEquiv_symm_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
open private isIso_of_locally_app isIso_sectionMap_iff tensor_frame tensorSection_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

variable {X : Scheme.{u}} {L E N : X.Modules}

/-- A local linear map out of a framed module is determined by its value on the frame. -/
private theorem frameValue_bijective {U V : X.Opens} (hVU : V ≤ U)
    (t : Section E U) (ht : IsIso (sectionMap t)) :
    Function.Bijective (fun f : HomOn E N V =>
      f.val.apply (Over.mk (𝟙 V)) (restrictSection (homOfLE hVU) t)) := by
  let t' (Z : Over V) : Section E Z.left := restrictSection (Z.hom ≫ homOfLE hVU) t
  let coord (Z : Over V) : Γ(X, Z.left) ≃ Section E Z.left :=
    Equiv.ofBijective (fun r => r • t' Z) ((isIso_sectionMap_iff t).mp ht Z.left
      ((leOfHom Z.hom).trans hVU))
  have coord_apply (Z : Over V) (r : Γ(X, Z.left)) :
      coord Z r = r • t' Z := rfl
  have restrict_smul (Y : X.Modules) {W W' : X.Opens} (i : W' ⟶ W)
      (r : Γ(X, W)) (z : Section Y W) :
      restrictSection i (r • z) = X.presheaf.map i.op r • restrictSection i z :=
    Y.map_smul i r z
  have restrict_comp (Y : X.Modules) {W W' W'' : X.Opens} (i : W'' ⟶ W') (j : W' ⟶ W)
      (z : Section Y W) : restrictSection i (restrictSection j z) =
      restrictSection (i ≫ j) z := LineBundles.restrictSection_comp i j z
  have eval (f : HomOn E N V) (Z : Over V) (r : Γ(X, Z.left)) :
      f.val.apply Z (coord Z r) =
        r • restrictSection Z.hom
          (f.val.apply (Over.mk (𝟙 V)) (restrictSection (homOfLE hVU) t)) := by
    let j : Z ⟶ Over.mk (𝟙 V) := Over.homMk Z.hom
    have h := congr($(f.val.naturality j.op) (restrictSection (homOfLE hVU) t))
    change f.val.apply Z (restrictSection Z.hom (restrictSection (homOfLE hVU) t)) =
      restrictSection Z.hom (f.val.apply (Over.mk (𝟙 V)) (restrictSection (homOfLE hVU) t)) at h
    rw [restrict_comp] at h
    exact (f.map_smul Z r (t' Z)).trans (congrArg (r • ·) h)
  constructor
  · intro f g h
    apply localHom_ext
    intro Z m
    obtain ⟨r, rfl⟩ := (coord Z).surjective m
    dsimp only at h
    rw [eval, eval, h]
  · intro z
    let app (Z : Over V) : Γ(E, Z.left) →+ Γ(N, Z.left) :=
      { toFun := fun a => (coord Z).symm a • restrictSection Z.hom z
        map_zero' := by
          have he : (coord Z).symm 0 = 0 := (coord Z).injective (by simp [coord])
          simp [he]
        map_add' := fun a b => by
          have he : (coord Z).symm (a + b) = (coord Z).symm a + (coord Z).symm b := by
            apply (coord Z).injective
            simp only [Equiv.apply_symm_apply]
            change _ = ((coord Z).symm a + (coord Z).symm b) • t' Z
            rw [add_smul]
            exact (congrArg₂ (· + ·) ((coord Z).apply_symm_apply a)
              ((coord Z).apply_symm_apply b)).symm
          rw [he, add_smul] }
    let f : HomOn E N V :=
      ⟨{ app := fun Z => AddCommGrpCat.ofHom (app Z.unop)
         naturality := by
           intro Z Z' h
           apply AddCommGrpCat.ext
           intro a
           obtain ⟨r, rfl⟩ := (coord Z.unop).surjective a
           have he : restrictSection h.unop.left (coord Z.unop r) =
               coord Z'.unop (X.presheaf.map h.unop.left.op r) := by
             rw [coord_apply, coord_apply, restrict_smul]
             unfold t'
             rw [restrict_comp, ← Category.assoc, Over.w]
           change (coord Z'.unop).symm (restrictSection h.unop.left (coord Z.unop r)) • _ =
             restrictSection h.unop.left ((coord Z.unop).symm (coord Z.unop r) • restrictSection Z.unop.hom z)
           rw [he, Equiv.symm_apply_apply, Equiv.symm_apply_apply, restrict_smul,
             restrict_comp, Over.w] },
       fun Z r a => by
         have he : (coord Z).symm (r • a) = r * (coord Z).symm a := by
           apply (coord Z).injective
           rw [Equiv.apply_symm_apply, coord_apply]
           rw [mul_smul]
           exact congrArg (r • ·) ((coord Z).apply_symm_apply a).symm
         change (coord Z).symm (r • a) • restrictSection Z.hom z =
           r • ((coord Z).symm a • restrictSection Z.hom z)
         rw [he, mul_smul]⟩
    refine ⟨f, ?_⟩
    have hone : coord (Over.mk (𝟙 V)) 1 = restrictSection (homOfLE hVU) t := by
      change (1 : Γ(X, V)) • restrictSection (𝟙 V ≫ homOfLE hVU) t = _
      simp
    change (coord (Over.mk (𝟙 V))).symm (restrictSection (homOfLE hVU) t) •
      restrictSection (Over.mk (𝟙 V)).hom z = z
    rw [← hone, Equiv.symm_apply_apply]
    simp [restrictSection]

private def curriedMultiplication (m : tensor L E ⟶ N) : L ⟶ internalHom E N :=
  tensorHomEquiv L E N m

private theorem curriedMultiplication_apply (m : tensor L E ⟶ N)
    (V : X.Opens) (s : Section L V) (t : Section E V) :
    ((internalHomCoefficients E N).toLocal V ((curriedMultiplication m).app V s)).val.apply
        (Over.mk (𝟙 V)) t =
      m.app V (tensorSection L E V s t) := by
  have h := (tensorHomEquiv_symm_app (curriedMultiplication m) V s t).symm
  rw [show (tensorHomEquiv L E N).symm (curriedMultiplication m) = m from
    (tensorHomEquiv L E N).symm_apply_apply m] at h
  exact h

private theorem curriedMultiplication_isIso (m : tensor L E ≅ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ (s : Section L U) (t : Section E U), IsIso (sectionMap s) ∧ IsIso (sectionMap t)) :
    IsIso (curriedMultiplication m.hom) := by
  apply isIso_of_locally_app
  intro x
  obtain ⟨U, hx, s, t, hs, ht⟩ := h x
  refine ⟨U, hx, fun V hVU => ?_⟩
  let tv := restrictSection (homOfLE hVU) t
  let sv := restrictSection (homOfLE hVU) s
  let es : Γ(X, V) ≃ Section L V :=
    Equiv.ofBijective (fun r => r • sv) ((isIso_sectionMap_iff s).mp hs V hVU)
  let et : Γ(X, V) ≃ Section (tensor L E) V :=
    Equiv.ofBijective (fun r => r • restrictSection (homOfLE hVU) (tensorSection L E U s t))
      ((isIso_sectionMap_iff _).mp (tensor_frame hs ht) V hVU)
  let f := (curriedMultiplication m.hom).app V
  let e := (internalHomCoefficients E N).toLocal V
  have he := (frameValue_bijective (N := N) hVU t ht).comp e.bijective
  have hm := ConcreteCategory.bijective_of_isIso (m.hom.app V)
  apply (ConcreteCategory.isIso_iff_bijective f).2
  apply (Function.Bijective.of_comp_iff' he _).mp
  apply (Function.Bijective.of_comp_iff _ es.bijective).mp
  have hcomp : (fun r : Γ(X, V) => (e (f (es r))).val.apply (Over.mk (𝟙 V)) tv) =
      fun r => m.hom.app V (et r) := by
    funext r
    change ((internalHomCoefficients E N).toLocal V
      ((curriedMultiplication m.hom).app V (r • sv))).val.apply (Over.mk (𝟙 V)) tv = _
    rw [curriedMultiplication_apply]
    apply congrArg (m.hom.app V)
    have hrest : restrictSection (homOfLE hVU) (tensorSection L E U s t) =
        tensorSection L E V sv tv :=
      LineBundles.restrictSection_tensorSection (homOfLE hVU) s t
    change tensorSection L E V (r • sv) tv =
      r • restrictSection (homOfLE hVU) (tensorSection L E U s t)
    rw [hrest]
    simpa only [one_smul, mul_one] using tensorSection_smul V r 1 sv tv
  change Function.Bijective (fun r : Γ(X, V) =>
    (e (f (es r))).val.apply (Over.mk (𝟙 V)) tv)
  rw [hcomp]
  exact hm.comp et.bijective

end Multiplication

section Projective

open AdvancedHomologicalAlgebra.CechToCohomology
  (intComputationDerivedIso natResolutionPlus natResolutionPlusι)
open SchemeFoundations.DerivedSchemeSections (baseCohomologyModelIso sections baseScalars)
open Specs.SchemeFoundations.AffineCoverCohomology (sectionsFunctor_eq)

variable {A : CommRingCat.{u}} {n : ℕ} (M : ProjectiveComparison A n)

private abbrev Sheaf := (P M.p).Modules

private abbrev RGamma :=
  derivedBaseSectionsValue (Model M.p).hom ⊤ ⋙ DerivedCategory.Plus.ι

local instance : (RGamma M).CommShift ℤ := by
  unfold RGamma derivedBaseSectionsValue
  infer_instance

private abbrev rgCohomology :=
  RGamma M ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0

private abbrev stalk := DerivedCategory.Plus.singleFunctor (Sheaf M) 0

private def sectionModelIso (q : ℕ) :
    stalk M ⋙ RGamma M ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} A) (q : ℤ) ≅
      baseCohomologyValue (Model M.p).hom ⊤ q :=
  baseCohomologyModelIso (Model M.p).hom ⊤ q

private theorem sectionsNegative (F : Sheaf M) (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj ((RGamma M).obj ((stalk M).obj F))) := by
  let S := sections (⊤ : (P M.p).Opens) ⋙ baseScalars (Model M.p).hom ⊤
  let I := injectiveResolution F
  let L := (S.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex
  let e := intComputationDerivedIso S F (natResolutionPlus I) (natResolutionPlusι I)
    (inferInstanceAs (QuasiIso I.ι')) (fun j => inferInstanceAs (Injective (I.cochainComplex.X j)))
  have hL : IsZero (L.homology i) := by
    apply (exactAt_iff_isZero_homology _ _).mp
    apply (L.sc i).exact_of_isZero_X₂
    exact S.map_isZero (I.cochainComplex.isZero_of_isStrictlyGE 0 i hi)
  exact hL.of_iso ((DerivedCategory.Plus.homologyFunctor _ i).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app L)

private theorem traceExponentUnique (a : Upper n (traceDegree n)) : a = traceExponent n := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  rcases a.property with h | h
  · subst n
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change a.val.val 0 = (-1 : ℤ)
    simpa [traceDegree, Index] using a.val.property
  · have hle (j : Index n) (_ : j ∈ (Finset.univ : Finset (Index n))) :
        a.val.val j ≤ (-1 : ℤ) := by have := h j; omega
    have hsum : ∑ j : Index n, a.val.val j = ∑ _j : Index n, (-1 : ℤ) := by
      rw [a.val.property]
      simp [traceDegree, Index]
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i)

private def traceCoefficientIso : H M.p (traceDegree n) n ≅ ModuleCat.of A A := by
  letI : Subsingleton (Upper n (traceDegree n)) :=
    ⟨fun a b => (traceExponentUnique a).trans (traceExponentUnique b).symm⟩
  exact ((M.upper (traceDegree n)).trans
    (Finsupp.uniqueLinearEquiv A A (traceExponent n))).toModuleIso

private theorem traceCoefficientIso_apply (x : H M.p (traceDegree n) n) :
    (traceCoefficientIso M).hom x = M.upper (traceDegree n) x (traceExponent n) := rfl

private theorem outsideEndpoints (d : ℤ) (i : ℤ) (h₀ : i ≠ 0) (hₙ : i ≠ (n : ℤ)) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((RGamma M).obj ((stalk M).obj (modelTwist M.p d)))) := by
  by_cases hi : i < 0
  · exact sectionsNegative M _ i hi
  · let q := i.toNat
    have hq : (q : ℤ) = i := Int.toNat_of_nonneg (by omega)
    rw [← hq]
    apply (M.vanishes q d (by omega) (by omega)).of_iso
    exact (sectionModelIso M q).app _

section ComplementaryTwist

open LineBundleSpecs
open FiniteLocallyFreeDualTensorSpecs
open Specs.SchemeFoundations.OrderedCechRoofComparison (inDerived Cech)
open Specs.SchemeFoundations.CechEvaluationComposition (EvaluationPairing CohomologyComparison)
open private chart_affine chart_covers trace_pairing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology

private abbrev traceTwist := modelTwist M.p (traceDegree n)
private abbrev complement (a : ℤ) := modelTwist M.p (traceDegree n - a)

private def twistFrameAt (a : ℤ) (i : Fin (n + 1)) : Section (modelTwist M.p a) (chart M.G {i}) :=
  signedFrame (frameOne M.D i) ((homToSheaf _ _).app (op (chart M.G {i})) (M.T.dualMap i)) a

private theorem twistFrameAt_isFrame (a : ℤ) (i : Fin (n + 1)) :
    IsIso (sectionMap (twistFrameAt M a i)) :=
  M.T.isFrame i a

private theorem twistCover : (⨆ i, Cover M.G (i : J.{u} n)) = ⊤ :=
  chart_covers M.C

private theorem twistLine (a : ℤ) : IsLineBundle (modelTwist M.p a) := by
  intro x
  have hx : x ∈ ⨆ i, Cover M.G (i : J.{u} n) := by rw [twistCover M]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  letI := twistFrameAt_isFrame M a i.down
  exact ⟨Cover M.G i, hi, ⟨(asIso (sectionMap (twistFrameAt M a i.down))).symm⟩⟩

private theorem line_finiteLocallyFree {X : Scheme.{u}} {E : X.Modules} (h : IsLineBundle E) :
    IsFiniteLocallyFree E := by
  intro x
  obtain ⟨U, hxU, ⟨e⟩⟩ := h x
  let I := ULift.{u} (Fin 1)
  let V := unit U.toScheme
  haveI : Unique I := ⟨⟨⟨0⟩⟩, fun _ => Subsingleton.elim _ _⟩
  let f : I → U.toScheme.Modules := fun _ => V
  let a : (∐ f) ≅ V := (colimit.isColimit (Discrete.functor f)).coconePointUniqueUpToIso
    (colimitCoconeOfUnique f).isColimit
  exact ⟨U, hxU, 1, ⟨e ≪≫ a.symm⟩⟩

private def twistMultiplication (a : ℤ) :
    tensor (complement M a) (modelTwist M.p a) ≅ traceTwist M :=
  M.T.mulIso (traceDegree n - a) a ≪≫
    eqToIso (congrArg (modelTwist M.p) (by omega : traceDegree n - a + a = traceDegree n))

private def twistHomIso (a : ℤ)
    (m : tensor (complement M a) (modelTwist M.p a) ≅ traceTwist M) :
    complement M a ≅ internalHom (modelTwist M.p a) (traceTwist M) := by
  letI : IsIso (curriedMultiplication m.hom) :=
    curriedMultiplication_isIso _ (by
      intro x
      have hx : x ∈ ⨆ i, Cover M.G (i : J.{u} n) := by rw [twistCover M]; trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact ⟨_, hi, twistFrameAt M _ i.down, twistFrameAt M _ i.down,
        twistFrameAt_isFrame M _ i.down, twistFrameAt_isFrame M _ i.down⟩)
  exact asIso (curriedMultiplication m.hom)

private abbrev complementaryHomIso (a : ℤ) := twistHomIso M a (twistMultiplication M a)

private theorem model_separated : IsSeparated (Model M.p).hom := by
  letI : IsProper
      (LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness.projectiveSpace A n).hom :=
    LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness.projectiveSpace_proper A n
  letI : IsSeparated (M.C.compare.hom ≫ (Model M.p).hom) := M.C.over_base ▸ inferInstance
  have he : IsSeparated (M.C.compare.inv ≫ M.C.compare.hom ≫ (Model M.p).hom) := inferInstance
  simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using he

private abbrev inPlusDerivedIso {X : Scheme.{u}} (F : X.Modules) (j : ℤ) :
    DerivedCategory.Plus.ι.obj (((DerivedCategory.Plus.singleFunctor X.Modules 0).obj F)⟦j⟧) ≅
      (inDerived F)⟦j⟧ :=
  (DerivedCategory.Plus.ι.commShiftIso j).app _

private def plusShiftHomEquiv (E N : Sheaf M) (j : ℤ) :
    ((stalk M).obj E ⟶ ((stalk M).obj N)⟦j⟧) ≃
      (inDerived E ⟶ (inDerived N)⟦j⟧) :=
  (Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).homEquiv.trans
    (Iso.homCongr (Iso.refl _) (inPlusDerivedIso N j))

private theorem plusShiftHomEquiv_apply {E N : Sheaf M} {j : ℤ}
    (g : (stalk M).obj E ⟶ ((stalk M).obj N)⟦j⟧) :
    plusShiftHomEquiv M E N j g = ShiftedHom.map g DerivedCategory.Plus.ι := by
  simp [plusShiftHomEquiv, Iso.homCongr_apply, inPlusDerivedIso, ShiftedHom.map]
  exact Category.id_comp _

private theorem plusShiftHomEquiv_naturality {E E' N : Sheaf M} {j : ℤ}
    (f : E' ⟶ E) (g : (stalk M).obj E ⟶ ((stalk M).obj N)⟦j⟧) :
    plusShiftHomEquiv M E' N j ((stalk M).map f ≫ g) =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor (Sheaf M) 0).map f) ≫
        plusShiftHomEquiv M E N j g := by
  simp only [plusShiftHomEquiv_apply, ShiftedHom.map, Functor.map_comp, Category.assoc]
  rfl

private abbrev twistShiftHomEquiv (a j : ℤ) :=
  plusShiftHomEquiv M (modelTwist M.p a) (traceTwist M) j

private theorem twistPairings :
    ∃ e : CohomologyComparison (Model M.p).hom (Cover M.G),
      (∀ {E N : Sheaf M} (hE : E.IsQuasicoherent) (hN : N.IsQuasicoherent)
        (f : E ⟶ N) (q : ℕ),
        (baseCohomologyValue (Model M.p).hom ⊤ q).map f ≫ (e N hN q).hom =
          (e E hE q).hom ≫ homologyMap
            ((Specs.SchemeFoundations.AffineCoverCohomology.orderedCechValue
              (Model M.p).hom (Cover M.G)).map f) q) ∧
      ∀ a : ℤ, Nonempty (EvaluationPairing (Model M.p).hom (Cover M.G) e
        (modelTwist M.p a) (traceTwist M) (M.quasicoherent (traceDegree n))) := by
  letI := model_separated M
  obtain ⟨e, P, _, _, he, _⟩ := SchemeFoundations.CechEvaluationComposition.evaluationComposition
    (Model M.p).hom (Cover M.G) (twistCover M) (fun i => chart_affine M.C (by simp))
  exact ⟨e, he, fun a => ⟨P _ _ (line_finiteLocallyFree (twistLine M a)) _⟩⟩

private def twistExtensionEquiv (a : ℤ) (q : ℕ) :
    H M.p (traceDegree n - a) q ≃
      ((stalk M).obj (modelTwist M.p a) ⟶ ((stalk M).obj (traceTwist M))⟦(q : ℤ)⟧) := by
  let e := (twistPairings M).choose
  let B := ((twistPairings M).choose_spec.2 a).some
  let l := (baseCohomologyValue (Model M.p).hom ⊤ q).mapIso (complementaryHomIso M a)
  exact l.toLinearEquiv.toEquiv.trans
    ((e _ B.hD q).toLinearEquiv.toEquiv.trans
      ((B.beta q).toEquiv.trans (twistShiftHomEquiv M a (q : ℤ)).symm))

private theorem twistExtensionsNegative (a j : ℤ) (hj : j < 0) :
    Subsingleton ((stalk M).obj (modelTwist M.p a) ⟶ ((stalk M).obj (traceTwist M))⟦j⟧) := by
  let t := DerivedCategory.TStructure.t (C := Sheaf M)
  haveI : t.IsLE (inDerived (modelTwist M.p a)) 0 :=
    inferInstanceAs (DerivedCategory.TStructure.t.IsLE
      ((DerivedCategory.singleFunctor (Sheaf M) 0).obj (modelTwist M.p a)) 0)
  haveI : t.IsGE (inDerived (traceTwist M)) 0 :=
    inferInstanceAs (DerivedCategory.TStructure.t.IsGE
      ((DerivedCategory.singleFunctor (Sheaf M) 0).obj (traceTwist M)) 0)
  letI := t.isGE_shift (inDerived (traceTwist M)) 0 j (-j) (by omega)
  letI : Subsingleton (inDerived (modelTwist M.p a) ⟶ (inDerived (traceTwist M))⟦j⟧) :=
    ⟨fun f g => (t.zero f 0 (-j) (by omega)).trans (t.zero g 0 (-j) (by omega)).symm⟩
  exact (twistShiftHomEquiv M a j).injective.subsingleton

private theorem twistExtensionsOutsideEndpoints (a j : ℤ) (h₀ : j ≠ 0) (hₙ : j ≠ (n : ℤ)) :
    Subsingleton ((stalk M).obj (modelTwist M.p a) ⟶ ((stalk M).obj (traceTwist M))⟦j⟧) := by
  by_cases hj : j < 0
  · exact twistExtensionsNegative M a j hj
  · let q := j.toNat
    have hq : (q : ℤ) = j := Int.toNat_of_nonneg (by omega)
    rw [← hq]
    have hz := M.vanishes q (traceDegree n - a) (by omega) (by omega)
    letI := (ModuleCat.isZero_iff_subsingleton.mp hz)
    exact (twistExtensionEquiv M a q).symm.injective.subsingleton

private theorem sectionUnit_isIso (a : ℤ) : IsIso (sectionUnit M.p a) := by
  dsimp only [sectionUnit]
  infer_instance

open Specs.SchemeFoundations.OrderedCechSource (restrictMap)
open SchemeFoundations.OrderedCechRoofComparison (internalHomCoefficients)
open private globalCochainEquiv globalCochainEquiv_apply
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OrderedCechRoofComparison

private def multiplicationByComplement (a : ℤ) (s : GlobalSections M.p (traceDegree n - a)) :
    modelTwist M.p a ⟶ traceTwist M :=
  multiplyBySection M.T s ≫
    eqToHom (congrArg (modelTwist M.p) (by omega : traceDegree n - a + a = traceDegree n))

private theorem multiplicationByComplement_bijective (a : ℤ) :
    Function.Bijective (multiplicationByComplement M a) := by
  let E := modelTwist M.p a
  let N := traceTwist M
  let c := complementaryHomIso M a
  let L := internalHomCoefficients E N
  let e := globalCochainEquiv L
  have hc : Function.Bijective (c.hom.app ⊤) :=
    ConcreteCategory.bijective_of_isIso (c.hom.app ⊤)
  have he (s : GlobalSections M.p (traceDegree n - a)) :
      e (c.hom.app ⊤ s) = multiplicationByComplement M a s := by
    apply Scheme.Modules.hom_ext
    intro V
    apply AddCommGrpCat.ext
    intro v
    have hh := congrArg (fun f : HomOn E N V =>
      f.val.apply (Over.mk (𝟙 V)) v)
      (globalCochainEquiv_apply L (c.hom.app ⊤ s) V)
    change (e (c.hom.app ⊤ s)).app V v =
      (L.toLocal V ((internalHom E N).val.map V.leTop.op (c.hom.app ⊤ s))).val.apply
        (Over.mk (𝟙 V)) v at hh
    let s' : Section (complement M a) ⊤ := s
    have hn : (internalHom E N).val.map V.leTop.op (c.hom.app ⊤ s) =
        c.hom.app V ((complement M a).val.map V.leTop.op s) :=
      (PresheafOfModules.naturality_apply c.hom.val V.leTop.op s').symm
    rw [hn] at hh
    have hm := curriedMultiplication_apply (twistMultiplication M a).hom V
      ((complement M a).val.map V.leTop.op s) v
    exact hh.trans hm
  rw [show multiplicationByComplement M a = e ∘ c.hom.app ⊤ by
    funext s; exact (he s).symm]
  exact e.bijective.comp hc

private def unshiftedHomEquiv (E N : Sheaf M) :
    (E ⟶ N) ≃ ((stalk M).obj E ⟶ ((stalk M).obj N)⟦(0 : ℤ)⟧) := by
  let S := stalk M
  let e := DerivedCategory.Plus.singleFunctorιIso (Sheaf M) 0
  letI : S.Full := Functor.Full.of_comp_faithful_iso e
  letI : S.Faithful := e.faithful_of_comp
  exact (Functor.FullyFaithful.ofFullyFaithful S).homEquiv.trans
    (Iso.homCongr (Iso.refl (S.obj E)) ((shiftFunctorZero _ ℤ).app (S.obj N)).symm)

private theorem unshiftedHomEquiv_apply {E N : Sheaf M} (f : E ⟶ N) :
    unshiftedHomEquiv M E N f = (stalk M).map f ≫
      ((shiftFunctorZero _ ℤ).app ((stalk M).obj N)).inv := by
  simp [unshiftedHomEquiv, Iso.homCongr_apply]

/-- At the top cohomology of the source, the dual class is a global section. -/
private theorem rightEndpoint (a : ℤ) :
    Function.Bijective (fun b : (stalk M).obj (modelTwist M.p a) ⟶
      ((stalk M).obj (traceTwist M))⟦(0 : ℤ)⟧ =>
        (rgCohomology M).shiftMap b (n : ℤ) (n : ℤ) (zero_add _)) := by
  let F := rgCohomology M
  let S := stalk M
  let E := modelTwist M.p a
  let N := traceTwist M
  let g := unshiftedHomEquiv M E N
  let e := sectionModelIso M n
  let d := Iso.homCongr (e.app E) (e.app N ≪≫ traceCoefficientIso M)
  letI := sectionUnit_isIso M (traceDegree n - a)
  let u := asIso (sectionUnit M.p (traceDegree n - a))
  obtain ⟨B, hB, _, hright, _⟩ := trace_pairing M
  let p := B a n 0 (Nat.add_zero n)
  letI : p.flip.IsPerfPair := (hB a n 0 (Nat.add_zero n)).flip
  have hperf := p.flip.toPerfPair.bijective
  let cod := (ModuleCat.homEquiv (M := H M.p a n) (N := ModuleCat.of A A)).symm
  have hfun : Function.Bijective (fun s : GlobalSections M.p (traceDegree n - a) =>
      cod (p.flip (u.hom s))) :=
    cod.bijective.comp (hperf.comp (ConcreteCategory.bijective_of_isIso u.hom))
  have hs := g.bijective.comp (multiplicationByComplement_bijective M a)
  apply (Function.Bijective.of_comp_iff _ hs).mp
  apply (Function.Bijective.of_comp_iff' d.bijective _).mp
  suffices hh : (fun s => d (F.shiftMap (g (multiplicationByComplement M a s))
      (n : ℤ) (n : ℤ) (zero_add _))) =
      (fun s => cod (p.flip (u.hom s))) by
    change Function.Bijective (fun s => d (F.shiftMap (g (multiplicationByComplement M a s))
      (n : ℤ) (n : ℤ) (zero_add _)))
    rw [hh]
    exact hfun
  funext s
  let m := multiplicationByComplement M a s
  have hshift : F.shiftMap (g m) (n : ℤ) (n : ℤ) (zero_add _) = (S ⋙ F.shift (n : ℤ)).map m := by
    have hg : g m = S.map m ≫ ((shiftFunctorZero _ ℤ).app (S.obj N)).inv :=
      unshiftedHomEquiv_apply M m
    rw [hg, F.shiftMap_comp', Functor.shiftMap, F.shiftIso_zero_hom_app,
      ← (F.shift (n : ℤ)).map_comp]
    have hzero :
        ((shiftFunctorZero (DerivedCategory.Plus (Sheaf M)) ℤ).app (S.obj N)).inv ≫
          (shiftFunctorZero (DerivedCategory.Plus (Sheaf M)) ℤ).hom.app (S.obj N) = 𝟙 _ :=
      ((shiftFunctorZero (DerivedCategory.Plus (Sheaf M)) ℤ).app (S.obj N)).inv_hom_id
    erw [hzero, (F.shift (n : ℤ)).map_id, Category.comp_id]
    rfl
  change d (F.shiftMap (g m) (n : ℤ) (n : ℤ) (zero_add _)) = _
  rw [hshift]
  change (e.inv.app E ≫ (S ⋙ F.shift (n : ℤ)).map m ≫ e.hom.app N ≫
    (traceCoefficientIso M).hom) = _
  have he : (S ⋙ F.shift (n : ℤ)).map m ≫ e.hom.app N =
      e.hom.app E ≫ (baseCohomologyValue (Model M.p).hom ⊤ n).map m :=
    e.hom.naturality m
  have hmove : e.inv.app E ≫ (S ⋙ F.shift (n : ℤ)).map m ≫ e.hom.app N ≫
      (traceCoefficientIso M).hom =
      (baseCohomologyValue (Model M.p).hom ⊤ n).map m ≫ (traceCoefficientIso M).hom :=
    (congrArg (fun h => e.inv.app E ≫ h ≫ (traceCoefficientIso M).hom) he).trans
      (by simp only [Category.assoc, Iso.inv_hom_id_app_assoc])
  rw [hmove]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h : (traceCoefficientIso M).hom (traceAction M.T s _ x) = B a n 0 _ x (u.hom s) :=
    (traceCoefficientIso_apply M _).trans (hright a x s).symm
  exact h

open Specs.SchemeFoundations.OrderedCechRoofComparison
  (IsClassComparison IsUnitCoefficients)
open Specs.SchemeFoundations.OrderedCechSource (postcompose precompose)
open Specs.SchemeFoundations.AffineCoverCohomology (orderedCechValue)
open SchemeFoundations.OrderedCechRoofComparison (classToDerived)
open private classToDerived_naturality singleMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OrderedCechRoofComparison
open private comparison_eq_classToDerived unitEvaluation_injective comparison_map_apply
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CechEvaluationComposition
open private frameEvaluation frameEvaluation_app tensorSymmetry_app
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
open private unitSectionMap unitSectionMap_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private def multiplyInOtherOrder (a : ℤ) :
    tensor (complement M a) (modelTwist M.p a) ≅ traceTwist M :=
  LineBundles.tensorSymmetry _ _ ≪≫ M.T.mulIso a (traceDegree n - a) ≪≫
    eqToIso (congrArg (modelTwist M.p) (by omega : a + (traceDegree n - a) = traceDegree n))

private def leftMultiplication (a : ℤ) (s : GlobalSections M.p a) :
    complement M a ⟶ traceTwist M :=
  multiplyBySection M.T s ≫
    eqToHom (congrArg (modelTwist M.p) (by omega : a + (traceDegree n - a) = traceDegree n))

set_option maxHeartbeats 1000000 in
private theorem leftMultiplication_eq (a : ℤ) (s : GlobalSections M.p a) :
    (twistHomIso M a (multiplyInOtherOrder M a)).hom ≫
      frameEvaluation (unitSectionMap (modelTwist M.p a) s) (traceTwist M) =
      leftMultiplication M a s := by
  let E := modelTwist M.p a
  let N := traceTwist M
  let L := complement M a
  let m := multiplyInOtherOrder M a
  let c := twistHomIso M a m
  let v := unitSectionMap E s
  apply Scheme.Modules.hom_ext
  intro V
  apply AddCommGrpCat.ext
  intro y
  let f := (internalHomCoefficients E N).toLocal V (c.hom.app V y)
  have hf : (homToSheaf E N).app (op V) f = c.hom.app V y := by
    apply ((internalHomCoefficients E N).toLocal V).injective
    exact SchemeFoundations.OrderedCechRoofComparison.internalHomCoefficients_eq E N V f
  change (frameEvaluation v N).app V (c.hom.app V y) = (leftMultiplication M a s).app V y
  have hframe : (frameEvaluation v N).app V (c.hom.app V y) =
      f.val.apply (Over.mk (𝟙 V)) (restrictSection V.leTop s) := by
    rw [← hf]
    refine (frameEvaluation_app v N V f).trans ?_
    have h := unitSectionMap_app E s V (1 : Γ(P M.p, V))
    change v.app V (1 : Γ(P M.p, V)) = (1 : Γ(P M.p, V)) • restrictSection V.leTop s at h
    rw [one_smul] at h
    exact congrArg (f.val.apply (Over.mk (𝟙 V))) h
  refine hframe.trans ((curriedMultiplication_apply m.hom V y (restrictSection V.leTop s)).trans ?_)
  let μ := (M.T.mulIso a (traceDegree n - a)).hom ≫
    eqToHom (congrArg (modelTwist M.p) (by omega : a + (traceDegree n - a) = traceDegree n))
  have hsym := tensorSymmetry_app L E V y (restrictSection V.leTop s)
  change μ.app V ((LineBundles.tensorSymmetry L E).hom.app V
    (tensorSection L E V y (restrictSection V.leTop s))) = _
  exact (congrArg (μ.app V) hsym).trans (by rfl)

private theorem cechPrecomposeUnit (a : ℤ)
    {e : CohomologyComparison (Model M.p).hom (Cover M.G)}
    (B : EvaluationPairing (Model M.p).hom (Cover M.G) e
      (modelTwist M.p a) (traceTwist M) (M.quasicoherent (traceDegree n)))
    (he : ∀ {E N : Sheaf M} (hE : E.IsQuasicoherent) (hN : N.IsQuasicoherent)
        (f : E ⟶ N) (q : ℕ),
        (baseCohomologyValue (Model M.p).hom ⊤ q).map f ≫ (e N hN q).hom =
          (e E hE q).hom ≫ homologyMap ((orderedCechValue
            (Model M.p).hom (Cover M.G)).map f) q)
    (v : unit (P M.p) ⟶ modelTwist M.p a) (q : ℕ)
    (x : (baseCohomologyValue (Model M.p).hom ⊤ q).obj
      (internalHom (modelTwist M.p a) (traceTwist M))) :
    B.gamma q ((e _ (M.quasicoherent (traceDegree n)) q).hom
      ((baseCohomologyValue (Model M.p).hom ⊤ q).map (frameEvaluation v (traceTwist M)) x)) =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor (Sheaf M) 0).map v) ≫
        B.beta q ((e _ B.hD q).hom x) := by
  let E := modelTwist M.p a
  let N := traceTwist M
  let p := (Model M.p).hom
  let U := Cover M.G
  let m := frameEvaluation v N
  have hlocal (V : (P M.p).Opens) (z : Section (internalHom E N) V) :
      B.localTarget.toLocal V (m.app V z) =
        postcompose (𝟙 N) (precompose v (B.localHom.toLocal V z)) := by
    apply unitEvaluation_injective V B.localTarget B.localTarget_eq
    dsimp only
    rw [B.localTarget_eq]
    let f := B.localHom.toLocal V z
    have hf : (homToSheaf E N).app (op V) f = z :=
      (B.localHom.toLocal V).injective (B.localHom_eq V f)
    rw [← hf, frameEvaluation_app, B.localHom_eq]
    rfl
  let K := B.middle.some
  let K' := B.source.some
  have eqBeta (y : (Cech p U (internalHom E N)).homology q) :
      B.beta q y = classToDerived p K B.localHom q y := by
    obtain ⟨z, rfl⟩ := ((ModuleCat.epi_iff_surjective
      ((Cech p U (internalHom E N)).homologyπ q)).mp inferInstance) y
    exact comparison_eq_classToDerived K B.localHom B.beta_eq q z
  have eqGamma (y : (Cech p U N).homology q) :
      B.gamma q y = classToDerived p K' B.localTarget q y := by
    obtain ⟨z, rfl⟩ := ((ModuleCat.epi_iff_surjective
      ((Cech p U N).homologyπ q)).mp inferInstance) y
    exact comparison_eq_classToDerived K' B.localTarget B.gamma_eq q z
  let y := (e _ B.hD q).hom x
  change B.gamma q ((e N _ q).hom ((baseCohomologyValue p ⊤ q).map m x)) =
    DerivedCategory.Q.map ((CochainComplex.singleFunctor (Sheaf M) 0).map v) ≫ B.beta q y
  rw [comparison_map_apply he B.hD (M.quasicoherent _), eqGamma, eqBeta]
  have h := classToDerived_naturality K K' v p B.localHom B.localTarget (𝟙 N) m hlocal q y
  have hid : (shiftFunctor (DerivedCategory (Sheaf M)) (q : ℤ)).map
      (DerivedCategory.Q.map ((CochainComplex.singleFunctor (Sheaf M) 0).map (𝟙 N))) =
      𝟙 _ := ((CochainComplex.singleFunctor (Sheaf M) 0) ⋙ DerivedCategory.Q ⋙
        shiftFunctor (DerivedCategory (Sheaf M)) (q : ℤ)).map_id N
  change _ = DerivedCategory.Q.map ((CochainComplex.singleFunctor (Sheaf M) 0).map v) ≫
    classToDerived p K B.localHom q y ≫
      (shiftFunctor (DerivedCategory (Sheaf M)) (q : ℤ)).map
        (DerivedCategory.Q.map ((CochainComplex.singleFunctor (Sheaf M) 0).map (𝟙 N))) at h
  rw [hid, Category.comp_id] at h
  exact h

open Specs.AdvancedHomologicalAlgebra.ClassicalDerivedValues (rightValue rightDegreeZeroUnit)
open Specs.AdvancedHomologicalAlgebra.SheafCohomology (resolutionModelMap)
open AdvancedHomologicalAlgebra.SheafCohomology (resolutionModelMap_isIso)
open AdvancedHomologicalAlgebra.CechToCohomology (mapExtendIso mapExtendIso_hom_f)
open Specs.SchemeFoundations.AffineCoverCohomology (sectionCohomologyIso)
open Specs.SchemeFoundations.OrderedCechRoofComparison (sectionComplex resolutionInt resolutionAugment)
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionsFunctor intEmbedding)
open private resolutionAugment_quasiIso resolutionInt_injective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OrderedCechRoofComparison

private def UnitClassRealization (a : ℤ)
    {e : CohomologyComparison (Model M.p).hom (Cover M.G)}
    (B : EvaluationPairing (Model M.p).hom (Cover M.G) e
      (modelTwist M.p a) (traceTwist M) (M.quasicoherent (traceDegree n)))
    (G : Sheaf M ⥤ ModuleCat.{u} A) [G.Additive] : Prop :=
    let E := modelTwist M.p a
    let N := traceTwist M
    let F := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) 0
    let S := stalk M
    ∃ ξ : ((F.shift (0 : ℤ)).obj (S.obj (unit (P M.p)))),
      ∃ e₀ : GlobalSections M.p a ≅ ((F.shift (0 : ℤ)).obj (S.obj E)),
      ∃ eₙ : ((F.shift (n : ℤ)).obj (S.obj N)) ≅ H M.p (traceDegree n) n,
        (∀ s : GlobalSections M.p a, e₀.hom s =
          ((F.shift (0 : ℤ)).map (S.map (unitSectionMap E s))) ξ) ∧
        (∀ x : H M.p (traceDegree n) n,
          let b := (plusShiftHomEquiv M (unit (P M.p)) N n).symm
            (B.gamma n ((e _ (M.quasicoherent _) n).hom x))
          eₙ.hom (F.shiftMap b (0 : ℤ) (n : ℤ) (add_zero _) ξ) = x)

private theorem cohomologyOfUnitClass_aux (a : ℤ)
    {e : CohomologyComparison (Model M.p).hom (Cover M.G)}
    (B : EvaluationPairing (Model M.p).hom (Cover M.G) e
      (modelTwist M.p a) (traceTwist M) (M.quasicoherent (traceDegree n))) :
    UnitClassRealization M a B (sectionsFunctor (Over.mk (Model M.p).hom)) := by
  let E := modelTwist M.p a
  let N := traceTwist M
  let U := unit (P M.p)
  let p := (Model M.p).hom
  let G := sectionsFunctor (Over.mk p)
  let F := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) 0
  let S := stalk M
  let I := injectiveResolution N
  let K := sectionComplex p I
  let J := (G.mapHomologicalComplex (.up ℤ)).obj (resolutionInt I)
  let ι := resolutionAugment I
  let hi := resolutionAugment_quasiIso I
  let Jiso := mapExtendIso G I.cocomplex intEmbedding
  let Jext := K.extendHomologyIso intEmbedding (j := n) (j' := (n : ℤ)) (by simp [intEmbedding])
  let Jcmp := (homologyFunctor (ModuleCat.{u} A) (.up ℤ) (n : ℤ)).mapIso Jiso ≪≫ Jext
  haveI : (resolutionInt I).IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE
      (I.cocomplex.extend (ComplexShape.embeddingUpIntGE 0)) 0
    infer_instance
  haveI : IsIso (resolutionModelMap G ι hi n) := resolutionModelMap_isIso G ι hi
    (fun i => by
      letI : Injective ((resolutionInt I).X i) := resolutionInt_injective I i
      exact AdvancedHomologicalAlgebra.AcyclicTermComparison.rightAcyclic_of_injective G _) n
  let cmp := (asIso (resolutionModelMap G ι hi n)).symm ≪≫ Jcmp
  let eN := cmp ≪≫ (I.isoRightDerivedObj G n).symm ≪≫ (sectionCohomologyIso p n).app N
  letI : IsIso (rightDegreeZeroUnit G) := AdvancedHomologicalAlgebra.ClassicalDerivedValues.rightZero
    _ _ G
  let e0 := (asIso (rightDegreeZeroUnit G)).app
  let ξ := (e0 U).hom (1 : Γ(P M.p, ⊤))
  refine ⟨ξ, e0 E, eN, ?_, ?_⟩
  · intro s
    have h := congr($((rightDegreeZeroUnit G).naturality (unitSectionMap E s))
      (1 : Γ(P M.p, ⊤)))
    have hs : G.map (unitSectionMap E s) (1 : Γ(P M.p, ⊤)) = s := by
      change (unitSectionMap E s).app ⊤ (1 : Γ(P M.p, ⊤)) = s
      rw [unitSectionMap_app, one_smul]
      exact ConcreteCategory.congr_hom ((modelTwist M.p a).presheaf.map_id (op ⊤)) s
    simp only [ConcreteCategory.comp_apply] at h
    rw [hs] at h
    exact h
  · obtain ⟨T, _, hT, hI⟩ := B.gamma_canonical
    let iso := (I.isoRightDerivedObj G n).symm ≪≫ (sectionCohomologyIso p n).app N
    have hzsurj : Function.Surjective (fun z : K.cycles n => iso.hom (K.homologyπ n z)) :=
      (ConcreteCategory.bijective_of_isIso iso.hom).surjective.comp
        ((ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance)
    intro x
    obtain ⟨z, rfl⟩ := hzsurj x
    obtain ⟨f, hf, hb⟩ := hI I n z
    let b := (plusShiftHomEquiv M U N n).symm
      (B.gamma n ((e _ (M.quasicoherent _) n).hom (iso.hom (K.homologyπ n z))))
    have hb' : ShiftedHom.map b DerivedCategory.Plus.ι ≫
        (shiftFunctor _ (n : ℤ)).map (DerivedCategory.Q.map ι) =
      ShiftedHom.map f DerivedCategory.Q := by
      have e_b : ShiftedHom.map b DerivedCategory.Plus.ι =
          B.gamma n ((e _ (M.quasicoherent _) n).hom (iso.hom (K.homologyπ n z))) :=
        by
          have h₁ := (plusShiftHomEquiv M U N n).apply_symm_apply
            (B.gamma n ((e _ (M.quasicoherent _) n).hom (iso.hom (K.homologyπ n z))))
          exact (plusShiftHomEquiv_apply M b).symm.trans h₁
      rw [e_b]
      exact hb
    let tx := I.cocomplex.extendXIso intEmbedding (i := n) (i' := (n : ℤ)) (by simp [intEmbedding])
    let ty := K.extendXIso intEmbedding (i := n) (i' := (n : ℤ)) (by simp [intEmbedding])
    let z' := (K.extendCyclesIso intEmbedding (by simp [intEmbedding] :
      intEmbedding.f n = (n : ℤ))).inv z
    let w := cyclesMap Jiso.inv (n : ℤ) z'
    let v := (singleObjXSelf (.up ℤ) 0 U).inv ≫ f.f 0 ≫
      ((resolutionInt I).shiftFunctorObjXIso (n : ℤ) 0 (n : ℤ) (zero_add _).symm).hom
    have hv : G.map (v ≫ tx.hom) (1 : Γ(P M.p, ⊤)) = K.iCycles n z := by
      have h₁ := congrArg (fun y : HomOn U (I.cocomplex.X n) ⊤ =>
        y.val.apply (Over.mk (𝟙 (⊤ : (P M.p).Opens))) (1 : Γ(P M.p, ⊤))) hf
      exact h₁.trans (hT _ _ _)
    have hw : J.iCycles (n : ℤ) w = G.map v (1 : Γ(P M.p, ⊤)) := by
      have hf' : Jiso.hom.f (n : ℤ) ≫ ty.hom = G.map tx.hom :=
        mapExtendIso_hom_f G I.cocomplex intEmbedding (by simp [intEmbedding])
      apply (ConcreteCategory.bijective_of_isIso (G.map tx.hom)).injective
      have hcyc : J.iCycles (n : ℤ) w = Jiso.inv.f (n : ℤ) ((K.extend intEmbedding).iCycles (n : ℤ) z') :=
        congr($(cyclesMap_i Jiso.inv (n : ℤ)) z')
      have hterm : Jiso.inv.f (n : ℤ) ≫ G.map tx.hom = ty.hom := by
        rw [← hf', ← Category.assoc, ← comp_f, Jiso.inv_hom_id, id_f, Category.id_comp]
      have h₁ := congr($(extendCyclesIso_inv_iCycles K intEmbedding
        (by simp [intEmbedding] : intEmbedding.f n = (n : ℤ))) z)
      calc
        G.map tx.hom (J.iCycles (n : ℤ) w) =
            ty.hom ((K.extend intEmbedding).iCycles (n : ℤ) z') := by
          exact (congrArg (G.map tx.hom ·) hcyc).trans
            (congrArg (fun g => g ((K.extend intEmbedding).iCycles (n : ℤ) z')) hterm)
        _ = K.iCycles n z := (congrArg (ty.hom ·) h₁).trans
          (congr($(ty.inv_hom_id) (K.iCycles n z)))
        _ = G.map tx.hom (G.map v (1 : Γ(P M.p, ⊤))) := hv.symm

    have hw' : Jcmp.hom (J.homologyπ (n : ℤ) w) = K.homologyπ n z := by
      have h₁ := congr($(homologyπ_naturality Jiso.inv (n : ℤ)) z')
      have h₂ := congr($(homologyπ_extendHomologyIso_inv K intEmbedding
        (by simp [intEmbedding] : intEmbedding.f n = (n : ℤ))) z)
      apply (ConcreteCategory.bijective_of_isIso Jcmp.inv).injective
      change Jcmp.inv (Jcmp.hom _) = Jcmp.inv _
      rw [← ConcreteCategory.comp_apply, Jcmp.hom_inv_id, ConcreteCategory.id_apply]
      exact h₁.symm.trans (congrArg (homologyMap Jiso.inv (n : ℤ) ·) h₂.symm)
    have happly := congr($(resolutionNumerator_evaluation G ι hi n f b hb')
      (1 : Γ(P M.p, ⊤)))
    have hchain := chainNumerator_evaluation G n f (1 : Γ(P M.p, ⊤)) w hw
    simp only [ConcreteCategory.comp_apply] at happly
    have hval : F.shiftMap b (0 : ℤ) (n : ℤ) (add_zero _) ξ =
        resolutionModelMap G ι hi n (J.homologyπ (n : ℤ) w) :=
      happly.trans (congrArg (resolutionModelMap G ι hi n ·) hchain)
    change eN.hom (F.shiftMap b (0 : ℤ) (n : ℤ) (add_zero _) ξ) = _
    rw [hval]
    change iso.hom (Jcmp.hom ((asIso (resolutionModelMap G ι hi n)).inv
      (resolutionModelMap G ι hi n (J.homologyπ (n : ℤ) w)))) = _
    have hc : (asIso (resolutionModelMap G ι hi n)).inv
        (resolutionModelMap G ι hi n (J.homologyπ (n : ℤ) w)) = J.homologyπ (n : ℤ) w :=
      ModuleCat.inv_hom_apply (asIso (resolutionModelMap G ι hi n)) _
    exact (congrArg (fun z => iso.hom (Jcmp.hom z)) hc).trans (congrArg (iso.hom ·) hw')

private theorem cohomologyOfUnitClass (a : ℤ)
    {e : CohomologyComparison (Model M.p).hom (Cover M.G)}
    (B : EvaluationPairing (Model M.p).hom (Cover M.G) e
      (modelTwist M.p a) (traceTwist M) (M.quasicoherent (traceDegree n))) :
    UnitClassRealization M a B (sections (⊤ : (P M.p).Opens) ⋙ baseScalars (Model M.p).hom ⊤) := by
  let prop (G : Sheaf M ⥤ ModuleCat.{u} A) : Prop := ∀ [G.Additive], UnitClassRealization M a B G
  have h : prop (sectionsFunctor (Over.mk (Model M.p).hom)) := by
    intro inst
    exact cohomologyOfUnitClass_aux M a B
  exact (congrArg prop (sectionsFunctor_eq (Model M.p).hom)).mp h

/-- At degree zero of the source, evaluation of the dual class is precomposition by a section. -/
private theorem leftEndpoint (a : ℤ) :
    Function.Bijective (fun b : (stalk M).obj (modelTwist M.p a) ⟶
      ((stalk M).obj (traceTwist M))⟦(n : ℤ)⟧ =>
        (rgCohomology M).shiftMap b (0 : ℤ) (n : ℤ) (add_zero _)) := by
  classical
  let E := modelTwist M.p a
  let N := traceTwist M
  let L := complement M a
  let F := rgCohomology M
  let S := stalk M
  let K := baseCohomologyValue (Model M.p).hom ⊤ n
  let e := (twistPairings M).choose
  let B := ((twistPairings M).choose_spec.2 a).some
  let c := twistHomIso M a (multiplyInOtherOrder M a)
  let g : H M.p (traceDegree n - a) n ≃ _ :=
    (K.mapIso c).toLinearEquiv.toEquiv.trans
      ((e _ B.hD n).toLinearEquiv.toEquiv.trans
        ((B.beta n).toEquiv.trans (plusShiftHomEquiv M E N n).symm))
  obtain ⟨ξ, e₀, eₙ, h₀, hₙ⟩ := cohomologyOfUnitClass M a B
  obtain ⟨pair, hPair, hleft, _, _⟩ := trace_pairing M
  let p := pair a 0 n (Nat.zero_add n)
  letI : p.flip.IsPerfPair := (hPair a 0 n (Nat.zero_add n)).flip
  letI := sectionUnit_isIso M a
  let u := asIso (sectionUnit M.p a)
  let d := Iso.homCongr (e₀.symm ≪≫ u) (eₙ ≪≫ traceCoefficientIso M)
  let cod := (ModuleCat.homEquiv (M := H M.p a 0) (N := ModuleCat.of A A)).symm
  let target (y : H M.p (traceDegree n - a) n) := cod (p.flip y)
  have hperf : Function.Bijective target := cod.bijective.comp p.flip.toPerfPair.bijective
  apply (Function.Bijective.of_comp_iff _ g.bijective).mp
  apply (Function.Bijective.of_comp_iff' d.bijective _).mp
  suffices hh : (fun y => d (F.shiftMap (g y) (0 : ℤ) (n : ℤ) (add_zero _))) = target by
    change Function.Bijective (fun y => d (F.shiftMap (g y) (0 : ℤ) (n : ℤ) (add_zero _)))
    rw [hh]
    exact hperf
  funext y
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso u.hom).surjective x
  let v := unitSectionMap E s
  let z := (K.map (leftMultiplication M a s)) y
  let b := (plusShiftHomEquiv M (unit (P M.p)) N n).symm
    (B.gamma n ((e _ (M.quasicoherent _) n).hom z))
  have hb : b = S.map v ≫ g y := by
    apply (plusShiftHomEquiv M (unit (P M.p)) N n).injective
    rw [plusShiftHomEquiv_naturality]
    have hgamma : plusShiftHomEquiv M (unit (P M.p)) N (n : ℤ) b =
        B.gamma n ((e _ (M.quasicoherent _) n).hom z) :=
      (plusShiftHomEquiv M (unit (P M.p)) N (n : ℤ)).apply_symm_apply _
    have hbeta : plusShiftHomEquiv M E N (n : ℤ) (g y) =
        B.beta n ((e _ B.hD n).hom (K.map c.hom y)) :=
      (plusShiftHomEquiv M E N (n : ℤ)).apply_symm_apply _
    rw [hgamma, hbeta]
    have h₁ := cechPrecomposeUnit M a B (twistPairings M).choose_spec.1 v n (K.map c.hom y)
    have hz : K.map (frameEvaluation v N) (K.map c.hom y) = z := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact congrArg (fun f => K.map f y) (leftMultiplication_eq M a s)
    exact (congrArg (fun z' : H M.p (traceDegree n) n =>
      B.gamma n ((e _ (M.quasicoherent _) n).hom z')) hz).symm.trans h₁
  have hcomp : F.shiftMap b (0 : ℤ) (n : ℤ) (add_zero _) =
      (F.shift (0 : ℤ)).map (S.map v) ≫ F.shiftMap (g y) (0 : ℤ) (n : ℤ) (add_zero _) := by
    rw [hb, F.shiftMap_comp']
  have hsource : (e₀.symm ≪≫ u).inv (u.hom s) = e₀.hom s := by
    change e₀.hom (u.inv (u.hom s)) = e₀.hom s
    rw [ModuleCat.inv_hom_apply]
  have hresult : (traceCoefficientIso M).hom
      (eₙ.hom (F.shiftMap (g y) (0 : ℤ) (n : ℤ) (add_zero _) ((e₀.symm ≪≫ u).inv (u.hom s)))) =
      p (u.hom s) y := by
    have h0s : e₀.hom s = (F.shift (0 : ℤ)).map (S.map v) ξ := h₀ s
    have hx : F.shiftMap (g y) (0 : ℤ) (n : ℤ) (add_zero _) ((e₀.symm ≪≫ u).inv (u.hom s)) =
        F.shiftMap b (0 : ℤ) (n : ℤ) (add_zero _) ξ :=
      (congrArg (F.shiftMap (g y) (0 : ℤ) (n : ℤ) (add_zero _) ·)
        (hsource.trans h0s)).trans (congr($(hcomp) ξ)).symm
    rw [hx]
    have hb_eval := hₙ z
    change eₙ.hom (((sections (⊤ : (P M.p).Opens) ⋙ baseScalars (Model M.p).hom ⊤).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) 0).shiftMap b 0 (n : ℤ)
      (add_zero _) ξ) = z at hb_eval
    -- The two presentations differ only by the associator around the inclusion.
    have hshift : F.shiftMap b (0 : ℤ) (n : ℤ) (add_zero _) =
      ((sections (⊤ : (P M.p).Opens) ⋙ baseScalars (Model M.p).hom ⊤).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) 0).shiftMap b 0 (n : ℤ) (add_zero _) :=
      shiftMap_assoc
        (sections (⊤ : (P M.p).Opens) ⋙ baseScalars (Model M.p).hom ⊤).rightDerivedFunctorPlus
        DerivedCategory.Plus.ι (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0) b _
    have hz : eₙ.hom (F.shiftMap b (0 : ℤ) (n : ℤ) (add_zero _) ξ) = z :=
      (congrArg (fun f => eₙ.hom (f ξ)) hshift).trans hb_eval
    exact (congrArg ((traceCoefficientIso M).hom ·) hz).trans
      ((traceCoefficientIso_apply M _).trans (hleft a s y).symm)

  exact hresult

private theorem cohomologyPairing (a i j : ℤ) (h : j + i = (n : ℤ)) :
    Function.Bijective (fun b : (stalk M).obj (modelTwist M.p a) ⟶
      ((stalk M).obj (traceTwist M))⟦j⟧ =>
        (rgCohomology M).shiftMap b i (n : ℤ) h) := by
  by_cases hi : i = 0
  · subst i
    have hj : j = (n : ℤ) := by omega
    subst j
    exact leftEndpoint M a
  by_cases hn : i = (n : ℤ)
  · subst i
    have hj : j = 0 := by omega
    subst j
    exact rightEndpoint M a
  have h₀ : j ≠ 0 := by omega
  have hₙ : j ≠ (n : ℤ) := by omega
  letI := twistExtensionsOutsideEndpoints M a j h₀ hₙ
  have hz : IsZero (((rgCohomology M).shift i).obj ((stalk M).obj (modelTwist M.p a))) :=
    outsideEndpoints M a i hi hn
  letI : Subsingleton ((((rgCohomology M).shift i).obj ((stalk M).obj (modelTwist M.p a))) ⟶
      (((rgCohomology M).shift (n : ℤ)).obj ((stalk M).obj (traceTwist M)))) :=
    ⟨fun f g => hz.eq_of_src f g⟩
  exact Function.bijective_of_subsingleton' _

end ComplementaryTwist

end Projective

theorem singleTwistPairing :
    Specs.SchemeFoundations.AmbientProjectiveSingleTwistPairing.SingleTwistPairing.{u} := by
  intro k _ n M
  dsimp only
  intro t _ a r
  letI : (RGamma M).CommShift ℤ := by unfold RGamma derivedBaseSectionsValue; infer_instance
  exact shiftedTrace_bijective (RGamma M) ((stalk M).obj (modelTwist M.p a))
    ((stalk M).obj (traceTwist M)) (n : ℤ) r t
    (cohomologyPairing M a (-r) ((n : ℤ) + r) (by omega))

end SchemeFoundations.AmbientProjectiveSingleTwistPairing
