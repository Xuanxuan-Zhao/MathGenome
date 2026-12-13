import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCechEvaluationShift

open CategoryTheory Pretriangulated Category MonoidalCategory GeoVolumeTwo.Etale.Cup
open HomologicalComplex
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
namespace GeoVolumeTwo.EtaCechEvaluationShift

section
variable {C : Type*} [Category* C] [Abelian C]
  (P : C) (i j : ℤ) (h : 1 + i = j)
local notation "S" => CochainComplex.singleFunctor C
local notation "t" => NatTrans.app (Iso.inv (SingleFunctors.shiftIso (CochainComplex.singleFunctors C) 1 i j h)) P

-- On opcycles the middle component of the shift is just reindexing.
private lemma single_shift :
    (singleObjHomologySelfIso (.up ℤ) i P).inv ≫
      (homologyFunctor C (.up ℤ) 0).shiftMap t i j h =
    (singleObjHomologySelfIso (.up ℤ) j P).inv := by
  change _ ≫ homologyMap t i ≫ (CochainComplex.ShiftSequence.shiftIso C 1 i j h).hom.app
    ((S j).obj P) = _
  rw [CochainComplex.ShiftSequence.shiftIso_hom_app,
    ← cancel_mono (((S j).obj P).homologyι j), assoc, assoc,
    singleObjHomologySelfIso_inv_homologyι, singleObjOpcyclesSelfIso_hom]
  erw [ShortComplex.homologyι_naturality,
    homologyι_naturality_assoc, singleObjHomologySelfIso_inv_homologyι_assoc,
    singleObjOpcyclesSelfIso_hom_assoc, p_opcyclesMap_assoc, ShortComplex.p_opcyclesMap]
  simp [CochainComplex.singleFunctors, singleObjXSelf, singleObjXIsoOfEq, XIsoOfEq]
  rfl

open DerivedCategory.Plus

-- Compare the lifted single functors with the localization of complexes.
private lemma map_inv :
    ShiftedHom.map (((singleFunctors C).shiftIso 1 i j h).inv.app P) ι =
      ShiftedHom.map t DerivedCategory.Q := by
  have hh : ι.map (((singleFunctors C).shiftIso 1 i j h).hom.app P) =
      (ι.commShiftIso 1).hom.app ((singleFunctor C j).obj P) ≫
      ((DerivedCategory.singleFunctors C).shiftIso 1 i j h).hom.app P := by
    unfold singleFunctors
    rw [SingleFunctors.map_lift_shiftIso_hom_app]
    simp
    rfl
  unfold ShiftedHom.map
  rw [← cancel_epi (ι.map (((singleFunctors C).shiftIso 1 i j h).hom.app P)),
    ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    id_comp, hh]
  simp [DerivedCategory.singleFunctors, SingleFunctors.postcomp, ← CategoryTheory.Functor.map_comp_assoc]
  erw [comp_id]

private lemma plus_shift {A B : DerivedCategory.Plus C} (a : A ⟶ B⟦(1 : ℤ)⟧) :
    (DerivedCategory.Plus.homologyFunctor C 0).shiftMap a i j h =
      (DerivedCategory.homologyFunctor C 0).shiftMap (ShiftedHom.map a ι) i j h := by
  let H₀ := DerivedCategory.homologyFunctor C 0
  change (H₀.shift i).map (ι.map a) ≫ 𝟙 _ ≫
    (H₀.shift i).map ((ι.commShiftIso (1 : ℤ)).hom.app B) ≫ 𝟙 _ ≫
    (H₀.shiftIso 1 i j h).hom.app (ι.obj B) = _
  rw [id_comp, id_comp, ← CategoryTheory.Functor.map_comp_assoc]
  rfl

private lemma gen_shift :
    (singleObjHomologySelfIso (.up ℤ) i P).inv ≫
      (DerivedCategory.homologyFunctorFactors C i).inv.app ((S i).obj P) ≫
      (DerivedCategory.Plus.homologyFunctor C 0).shiftMap
        (((singleFunctors C).shiftIso 1 i j h).inv.app P) i j h =
    (singleObjHomologySelfIso (.up ℤ) j P).inv ≫
      (DerivedCategory.homologyFunctorFactors C j).inv.app ((S j).obj P) := by
  rw [plus_shift, map_inv, DerivedCategory.shiftMap_homologyFunctor_map_Q t i j h,
    Iso.inv_hom_id_app_assoc, ← assoc, single_shift]

private lemma evaluate_shift {A B : DerivedCategory.Plus C}
    (f : (singleFunctor C i).obj P ⟶ A) (g : (singleFunctor C j).obj P ⟶ B)
    (d : A ⟶ B⟦(1 : ℤ)⟧)
    (hg : g⟦(1 : ℤ)⟧' = ((singleFunctors C).shiftIso 1 i j h).hom.app P ≫ f ≫ d) :
    evaluate P i (K := A.obj) f.hom ≫
      (DerivedCategory.Plus.homologyFunctor C 0).shiftMap d i j h =
    evaluate P j (K := B.obj) g.hom := by
  have he : f ≫ d = ((singleFunctors C).shiftIso 1 i j h).inv.app P ≫ g⟦(1 : ℤ)⟧' := by
    rw [hg, Iso.inv_hom_id_app_assoc]
  let F := DerivedCategory.Plus.homologyFunctor C 0
  unfold evaluate
  change (_ ≫ _ ≫ (F.shift i).map f) ≫ F.shiftMap d i j h = _ ≫ _ ≫ (F.shift j).map g
  rw [assoc, assoc, ← CategoryTheory.Functor.shiftMap_comp', he,
    CategoryTheory.Functor.shiftMap_comp, ← assoc _ _ ((F.shift j).map g),
    ← assoc _ _ ((F.shift j).map g), gen_shift, assoc]

end

open DerivedCategory.Plus

theorem evaluationShift :
  ∀ (R : Type u) [Field R] [Finite R]
    (T : Triangle (DerivedCategory.Plus (ModuleCat.{u} R))) (n : ℕ)
    (f : generator R n ⟶ T.obj₃) (g : generator R (n+1) ⟶ T.obj₁),
    g⟦(1 : ℤ)⟧' =
      (((singleFunctors (ModuleCat.{u} R)).shiftIso 1 n (n+1) (by omega)).hom.app
        (𝟙_ (ModuleCat.{u} R))) ≫ f ≫ T.mor₃ →
    ((H R 0).homologySequenceδ T n (n+1 : ℤ) rfl).hom (evalPlus R n f) =
      evalPlus R (n+1) g := by
  intro R _ _ T n f g hg
  have e := evaluate_shift (𝟙_ (ModuleCat.{u} R)) n (n+1) (by omega)
    (A := T.obj₃) (B := T.obj₁) f g T.mor₃ hg
  exact congrArg (fun z => z.hom (1 : R)) e

end GeoVolumeTwo.EtaCechEvaluationShift
