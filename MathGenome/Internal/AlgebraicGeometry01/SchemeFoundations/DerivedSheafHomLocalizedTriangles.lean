import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomLocalizedTriangles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomLocalizedModels
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomCochainConeTriangles

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open Specs.SchemeFoundations.DerivedSheafHomCochains
open Specs.SchemeFoundations.DerivedSheafHomLocalizedModels
open CochainComplex.mappingCone

universe u

namespace SchemeFoundations.DerivedSheafHom.LocalizedTriangles

open LocalizedModels
open CochainConeTriangles
open Specs.SchemeFoundations.DerivedSheafHomCochainConeTriangles (MapLaws)

attribute [local instance] HasDerivedCategory.standard

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} {H : InternalMaps.{u}} {S : SignedModel H}

private theorem coneMapLaws (H : InternalMaps.{u}) : MapLaws H where
  map_id := (internalMapLaws H).id
  map_comp := (internalMapLaws H).comp
  map_zero_left := (internalMapLaws H).left_zero
  map_zero_right := (internalMapLaws H).right_zero
  map_neg_left := (internalMapLaws H).left_neg
  map_neg_right := (internalMapLaws H).right_neg
  map_add_right := (internalMapLaws H).right_add

private def firstConeImageIso (sh : ShiftComparisons S)
    {A B : Complex X} (f : A ⟶ B) (I : Complex X) :
    letI := signedFirstCommShift sh I
    (signedFirst S I).mapTriangle.obj
      ((triangleOpEquivalence (Complex X)).functor.obj (op (triangle f))) ≅
      firstConeImage sh f I := by
  letI := signedFirstCommShift sh I
  let F := signedFirst S I
  let K := CochainComplex.mappingCone f
  let T := (triangleOpEquivalence (Complex X)).functor.obj (op (triangle f))
  have hOp : ((shiftFunctorOpIso (Complex X) 1 (-1) (by decide)).app (op K)).inv =
      𝟙 _ := rfl
  have hShift : (F.commShiftIso (1 : ℤ)).hom.app (op K) = (sh.left K I (-1)).inv := by
    have h' := congrArg Iso.inv (signedFirstComponent sh K I (-1))
    change F.map ((shiftFunctorOpIso (Complex X) 1 (-1) (by decide)).app (op K)).inv ≫
      (F.commShiftIso (1 : ℤ)).hom.app (op K) = (sh.left K I (-1)).inv at h'
    rw [hOp, F.map_id, Category.id_comp] at h'
    exact h'
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app (op K)) ≫
        (shiftFunctor (Complex X) (1 : ℤ)).map (𝟙 _) =
      𝟙 _ ≫ F.map T.mor₃ ≫ (sh.left K I (-1)).inv ≫ eqToHom _
    have hId := (shiftFunctor (Complex X) (1 : ℤ)).map_id (F.obj (op K))
    erw [hId, Category.comp_id, hShift, Category.id_comp]
    exact (congrArg (fun g => F.map T.mor₃ ≫ g)
      (Category.comp_id (sh.left K I (-1)).inv)).symm

/-- Exactness in the ambient opposite source category for an injective coefficient model. -/
private theorem ambientFirstTrianglesOnModel (sh : ShiftComparisons S) (cone : ConeComparisons S)
    (I : InjectiveComplex X) :
    letI := ambientFirstShift sh ((injectiveQ X).obj I)
    (ambientFirst (derivedHomUnbounded S X) ((injectiveQ X).obj I)).IsTriangulated := by
  letI := ambientFirstShift sh ((injectiveQ X).obj I)
  letI := signedFirstCommShift sh I.obj
  let Q : Complex X ⥤ DC X := DerivedCategory.Q
  let P := ambientFirst (derivedHomUnbounded S X) ((injectiveQ X).obj I)
  let F := signedFirst S I.obj
  let e := ambientFirstRepresentativeIso S I
  letI : NatTrans.CommShift e.hom ℤ := ambientFirstRepresentativeCommShift sh I
  refine ⟨fun T hT => ?_⟩
  obtain ⟨T', hT', ⟨i⟩⟩ := (mem_distTriang_op_iff' T).mp hT
  obtain ⟨A, B, f, ⟨j⟩⟩ := (DerivedCategory.mem_distTriang_iff T').mp hT'
  let U := (triangleOpEquivalence (Complex X)).functor.obj (op (triangle f))
  have k : T ≅ Q.op.mapTriangle.obj U :=
    i ≪≫ (triangleOpEquivalence (DC X)).functor.mapIso (Iso.op j.symm) ≪≫
      Q.mapTriangleOpCompTriangleOpEquivalenceFunctorApp (triangle f)
  let V := triangle (totalMap S f (𝟙 I.obj))
  have hV : Q.mapTriangle.obj V ∈ distTriang (DC X) :=
    DerivedCategory.mappingCone_triangle_distinguished _
  have m : P.mapTriangle.obj T ≅ (Q.mapTriangle.obj V).invRotate :=
    P.mapTriangle.mapIso k ≪≫ (Functor.mapTriangleCompIso Q.op P).symm.app U ≪≫
      (Functor.mapTriangleIso e).app U ≪≫ (Functor.mapTriangleCompIso F Q).app U ≪≫
      Q.mapTriangle.mapIso (firstConeImageIso sh f I.obj ≪≫
        firstCochainConeTriangle (coneMapLaws H) sh cone f I.obj) ≪≫
      Q.mapTriangleInvRotateIso.symm.app V
  exact (distinguished_iff_of_iso m).mpr (inv_rot_of_distTriang _ hV)

private theorem ambientFirstTriangles (sh : ShiftComparisons S) (cone : ConeComparisons S)
    (M : DerivedCategory.Plus X.Modules) :
    letI := ambientFirstShift sh M
    (ambientFirst (derivedHomUnbounded S X) M).IsTriangulated := by
  letI := ambientFirstShift sh M
  letI := injectiveQ_isLocalization X
  obtain ⟨I, ⟨e⟩⟩ :=
    (Localization.essSurj (injectiveQ X) (injectiveHomProperty X)).mem_essImage M
  letI := ambientFirstShift sh ((injectiveQ X).obj I)
  letI := ambientFirstTrianglesOnModel sh cone I
  letI := ambientFirstFixedInput sh e
  exact Functor.isTriangulated_of_iso (ambientFirstIso (derivedHomUnbounded S X) e)

/-- Signed derived sheaf Hom is triangulated in the opposite bounded source. -/
theorem derivedFirstTriangles (sh : ShiftComparisons S) (cone : ConeComparisons S)
    (M : DerivedCategory.Plus X.Modules) :
    letI := derivedFirstShift sh M
    ((localizedModel S).first M).IsTriangulated := by
  letI := derivedFirstShift sh M
  letI := ambientFirstShift sh M
  letI := ambientFirstTriangles sh cone M
  letI := derivedFirstAmbientCommShift sh M
  exact (Functor.isTriangulated_iff_comp_right (derivedFirstAmbientIso S M)).mpr
    inferInstance

private def secondConeImageIso (sh : ShiftComparisons S)
    (A : Complex X) {B C : Complex X} (f : B ⟶ C) :
    letI := signedSecondCommShift sh A
    (signedSecond S A).mapTriangle.obj (triangle f) ≅ secondConeImage sh A f := by
  letI := signedSecondCommShift sh A
  exact Iso.refl _

section InjectiveCone

set_option allowUnsafeReducibility true in
attribute [local reducible] ObjectProperty.hasShift ObjectProperty.commShiftι

private def injectiveConeTriangle {I J : InjectiveComplex X} (f : I ⟶ J) :
    Triangle (InjectiveComplex X) :=
  Triangle.mk f
    ((injectivePlus X).homMk (Y := injectiveModelCone f) (inr f.hom))
    ((injectivePlus X).homMk (Y := I⟦(1 : ℤ)⟧) (triangle f.hom).mor₃)

private def injectiveConeTriangleIso {I J : InjectiveComplex X} (f : I ⟶ J) :
    ((injectivePlus X).ι).mapTriangle.obj (injectiveConeTriangle f) ≅ triangle f.hom := by
  let U := (injectivePlus X).ι
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h : (U.commShiftIso (1 : ℤ)).hom.app I = 𝟙 _ := by
      with_unfolding_all rfl
    change ((triangle f.hom).mor₃ ≫ (U.commShiftIso (1 : ℤ)).hom.app I) ≫
      (shiftFunctor (Complex X) (1 : ℤ)).map (𝟙 _) = 𝟙 _ ≫ (triangle f.hom).mor₃
    have hId := (shiftFunctor (Complex X) (1 : ℤ)).map_id I.obj
    erw [hId, h, Category.id_comp, Category.comp_id, Category.comp_id]

private theorem injectiveConeTriangle_distinguished {I J : InjectiveComplex X} (f : I ⟶ J) :
    (injectiveQ X).mapTriangle.obj (injectiveConeTriangle f) ∈
      distTriang (DerivedCategory.Plus X.Modules) := by
  let Q : Complex X ⥤ DC X := DerivedCategory.Q
  let L := injectiveQ X
  let P := DerivedCategory.Plus.ι (C := X.Modules)
  let U := (injectivePlus X).ι
  let V := injectiveToPlus X
  let C := CochainComplex.Plus.ι X.Modules
  let Q' := DerivedCategory.Plus.Q (C := X.Modules)
  let i : V ⋙ C ≅ U := Iso.refl _
  letI : NatTrans.CommShift i.hom ℤ := by
    with_unfolding_all exact Functor.CommShift.ofComp_compatibility i ℤ
  let e : L ⋙ P ≅ U ⋙ Q := Functor.associator V Q' P ≪≫
    Functor.isoWhiskerLeft V (DerivedCategory.Plus.QCompιIso X.Modules) ≪≫
    (Functor.associator V C Q).symm ≪≫ Functor.isoWhiskerRight i Q
  letI : NatTrans.CommShift e.hom ℤ := by
    simp only [e, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Iso.symm_hom]
    infer_instance
  let T := injectiveConeTriangle f
  refine (P.map_distinguished_iff (L.mapTriangle.obj T)).mp ?_
  have k : P.mapTriangle.obj (L.mapTriangle.obj T) ≅
      Q.mapTriangle.obj (triangle f.hom) :=
    (Functor.mapTriangleCompIso L P).symm.app T ≪≫ (Functor.mapTriangleIso e).app T ≪≫
      (Functor.mapTriangleCompIso U Q).app T ≪≫
      Q.mapTriangle.mapIso (injectiveConeTriangleIso f)
  exact (distinguished_iff_of_iso k).mpr (DerivedCategory.mappingCone_triangle_distinguished _)

end InjectiveCone

/-- Exactness in the coefficient variable for a fixed source cochain model. -/
private theorem ambientSecondTrianglesOnModel (sh : ShiftComparisons S)
    (cone : ConeComparisons S) (A : Complex X) :
    letI := ambientSecondShift sh (DerivedCategory.Q.obj A)
    (ambientSecond (derivedHomUnbounded S X) (DerivedCategory.Q.obj A)).IsTriangulated := by
  let Q : Complex X ⥤ DC X := DerivedCategory.Q
  let L := injectiveQ X
  let U := (injectivePlus X).ι
  let P := ambientSecond (derivedHomUnbounded S X) (Q.obj A)
  let F := signedSecond S A
  letI := ambientSecondShift sh (Q.obj A)
  letI := signedSecondCommShift sh A
  let e := ambientSecondRepresentativeIso S A
  letI : NatTrans.CommShift e.hom ℤ := ambientSecondRepresentativeCommShift sh A
  letI := injectiveQ_isLocalization X
  have hL := Localization.essSurj L (injectiveHomProperty X)
  refine ⟨fun T hT => ?_⟩
  obtain ⟨I, ⟨eI⟩⟩ := hL.mem_essImage T.obj₁
  obtain ⟨J, ⟨eJ⟩⟩ := hL.mem_essImage T.obj₂
  obtain ⟨f, hf⟩ := L.map_surjective (eI.hom ≫ T.mor₁ ≫ eJ.inv)
  let K := injectiveConeTriangle f
  have k : L.mapTriangle.obj K ≅ T :=
    isoTriangleOfIso₁₂ _ _ (injectiveConeTriangle_distinguished f) hT eI eJ (by
      change L.map f ≫ eJ.hom = eI.hom ≫ T.mor₁
      simp only [hf, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  let W := triangle (totalMap S (𝟙 A) f.hom)
  have m : P.mapTriangle.obj T ≅ Q.mapTriangle.obj W :=
    P.mapTriangle.mapIso k.symm ≪≫ (Functor.mapTriangleCompIso L P).symm.app K ≪≫
      (Functor.mapTriangleIso e).app K ≪≫ (Functor.mapTriangleCompIso U (F ⋙ Q)).app K ≪≫
      (F ⋙ Q).mapTriangle.mapIso (injectiveConeTriangleIso f) ≪≫
      (Functor.mapTriangleCompIso F Q).app (triangle f.hom) ≪≫
      Q.mapTriangle.mapIso (secondConeImageIso sh A f.hom ≪≫
        (secondCochainConeTriangle (coneMapLaws H) sh cone A f.hom).symm)
  exact (distinguished_iff_of_iso m).mpr (DerivedCategory.mappingCone_triangle_distinguished _)

private theorem ambientSecondTriangles (sh : ShiftComparisons S) (cone : ConeComparisons S)
    (G : DC X) :
    letI := ambientSecondShift sh G
    (ambientSecond (derivedHomUnbounded S X) G).IsTriangulated := by
  letI := ambientSecondShift sh G
  obtain ⟨A, ⟨e⟩⟩ :=
    Functor.EssSurj.mem_essImage (DerivedCategory.Q (C := X.Modules)) G
  letI := ambientSecondShift sh (DerivedCategory.Q.obj A)
  letI := ambientSecondTrianglesOnModel sh cone A
  letI := ambientSecondFixedInput sh e.symm
  exact Functor.isTriangulated_of_iso (ambientSecondIso (derivedHomUnbounded S X) e.symm)

/-- Signed derived sheaf Hom is triangulated in the bounded-below coefficient. -/
theorem derivedSecondTriangles (sh : ShiftComparisons S) (cone : ConeComparisons S)
    (G : DerivedCategory.Bounded X.Modules) :
    letI := derivedSecondShift sh G
    ((localizedModel S).second G).IsTriangulated := by
  letI := derivedSecondShift sh G
  letI := ambientSecondShift sh (DerivedCategory.Bounded.ι.obj G)
  letI := ambientSecondTriangles sh cone (DerivedCategory.Bounded.ι.obj G)
  letI := derivedSecondAmbientCommShift sh G
  exact (Functor.isTriangulated_iff_comp_right (derivedSecondAmbientIso S G)).mpr
    inferInstance

/-- Both exact structures belong to the localized model with its original signed shifts. -/
theorem construction : Specs.SchemeFoundations.DerivedSheafHomLocalizedTriangles.constructionType.{u} :=
  fun sh cone ev => ⟨modelConstruction sh ev, derivedFirstTriangles sh cone,
    derivedSecondTriangles sh cone⟩

end SchemeFoundations.DerivedSheafHom.LocalizedTriangles
