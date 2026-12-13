import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCechAdjunctionShift
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup HomologicalComplex AlgebraicTopology SimplexCategory
open scoped Simplicial
open Functor.OplaxMonoidal Opposite
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory

open GeoVolumeTwo.Etale.CechCup DerivedCategory.Plus
namespace GeoVolumeTwo.EtaCechAdjunctionShift
open Category
section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
  (F : C ⥤ D) [F.CommShift ℤ] (G : D ⥤ E) [G.CommShift ℤ]
  {X Y X' Y' : C}

private def move (d : X⟦(1 : ℤ)⟧ ⟶ Y) :
    (F.obj X)⟦(1 : ℤ)⟧ ⟶ F.obj Y :=
  (F.commShiftIso (1 : ℤ)).inv.app X ≫ F.map d

private lemma move_comp (d : X⟦(1 : ℤ)⟧ ⟶ Y) :
    move (F ⋙ G) d = move G (move F d) := by
  simp only [move, Functor.commShiftIso_comp_inv_app, Functor.comp_map, Functor.map_comp, assoc]

private lemma move_nat {F F' : C ⥤ D} [F.CommShift ℤ] [F'.CommShift ℤ]
    (t : F ⟶ F') [NatTrans.CommShift t ℤ] (d : X⟦(1 : ℤ)⟧ ⟶ Y) :
    (t.app X)⟦(1 : ℤ)⟧' ≫ move F' d = move F d ≫ t.app Y := by
  simp only [move, NatTrans.shift_app t, assoc, Iso.hom_inv_id_app_assoc,
    t.naturality]

private lemma move_map {d : X⟦(1 : ℤ)⟧ ⟶ Y} {e : X'⟦(1 : ℤ)⟧ ⟶ Y'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} (h : f⟦(1 : ℤ)⟧' ≫ e = d ≫ g) :
    (F.map f)⟦(1 : ℤ)⟧' ≫ move F e = move F d ≫ F.map g := by
  rw [move, move, F.commShiftIso_inv_naturality_assoc, assoc, ← F.map_comp, h, F.map_comp]

private lemma move_inj [F.Faithful] {d e : X⟦(1 : ℤ)⟧ ⟶ Y} (h : move F d = move F e) :
    d = e := F.map_injective ((cancel_epi _).mp h)
end

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (U : C) (i j : ℤ) (h : 1+i=j)
private def step : (singlePlus U j)⟦(1 : ℤ)⟧ ⟶ singlePlus U i :=
  (CochainComplex.Plus.ι C).preimage
    (((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).hom.app (singlePlus U j) ≫
      ((CochainComplex.singleFunctors C).shiftIso 1 i j h).hom.app U)

private lemma step_image :
    move (CochainComplex.Plus.ι C) (step U i j h) =
      ((CochainComplex.singleFunctors C).shiftIso 1 i j h).hom.app U := by
  rw [move, step, Functor.map_preimage, Iso.inv_hom_id_app_assoc]

private lemma step_Q :
    move Q (step U i j h) = ((singleFunctors C).shiftIso 1 i j h).hom.app U := by
  apply move_inj ι
  have q := move_nat (QCompιIso C).hom (step U i j h)
  simp only [QCompιIso_hom_app, move_comp, step_image] at q
  erw [CategoryTheory.Functor.map_id, id_comp, comp_id] at q
  rw [← q]
  unfold move
  unfold DerivedCategory.Plus.singleFunctors
  erw [SingleFunctors.map_lift_shiftIso_hom_app]
  simp [DerivedCategory.singleFunctors, SingleFunctors.postcomp_shiftIso_hom_app]
  erw [Iso.inv_hom_id_app_assoc]
  rfl

variable (F : C ⥤ D) [F.Additive] (V : D) (u : V ⟶ F.obj U)
private lemma raw_square
    (f : S V j ⟶ (F.mapHomologicalComplex (.up ℤ)).obj (S U j))
    (g : S V i ⟶ (F.mapHomologicalComplex (.up ℤ)).obj (S U i))
    (hf : (singleObjXSelf (.up ℤ) j V).inv ≫ f.f j =
      u ≫ F.map (singleObjXSelf (.up ℤ) j U).inv)
    (hg : (singleObjXSelf (.up ℤ) i V).inv ≫ g.f i =
      u ≫ F.map (singleObjXSelf (.up ℤ) i U).inv) :
    f⟦(1 : ℤ)⟧' ≫ move (F.mapHomologicalComplex (.up ℤ))
      (((CochainComplex.singleFunctors C).shiftIso 1 i j h).hom.app U) =
    ((CochainComplex.singleFunctors D).shiftIso 1 i j h).hom.app V ≫ g := by
  obtain rfl : j = i + 1 := by omega
  rw [← cancel_epi (((CochainComplex.singleFunctors D).shiftIso 1 i (i+1) h).inv.app V),
    Iso.inv_hom_id_app_assoc]
  apply from_single_hom_ext
  rw [← cancel_epi (singleObjXSelf (.up ℤ) i V).inv, hg]
  simp [move, CochainComplex.singleFunctors, singleObjXSelf, singleObjXIsoOfEq,
    S] at hf ⊢
  erw [← assoc, hf, assoc, ← F.map_comp, eqToHom_trans]

private lemma plus_square
    (f : singlePlus V j ⟶ F.mapCochainComplexPlus.obj (singlePlus U j))
    (g : singlePlus V i ⟶ F.mapCochainComplexPlus.obj (singlePlus U i))
    (hf : (singleObjXSelf (.up ℤ) j V).inv ≫ f.hom.f j =
      u ≫ F.map (singleObjXSelf (.up ℤ) j U).inv)
    (hg : (singleObjXSelf (.up ℤ) i V).inv ≫ g.hom.f i =
      u ≫ F.map (singleObjXSelf (.up ℤ) i U).inv) :
    f⟦(1 : ℤ)⟧' ≫ move F.mapCochainComplexPlus (step U i j h) =
      step V i j h ≫ g := by
  have q := move_nat F.mapCochainComplexPlusCompι.hom (step U i j h)
  simp only [Functor.mapCochainComplexPlusCompι_hom_app,
    move_comp, step_image] at q
  erw [CategoryTheory.Functor.map_id, id_comp, comp_id] at q
  let I := CochainComplex.Plus.ι D
  apply I.map_injective
  rw [← cancel_epi ((I.commShiftIso (1 : ℤ)).inv.app (singlePlus V j)),
    I.map_comp, I.map_comp, ← I.commShiftIso_inv_naturality_assoc]
  change (I.map f)⟦(1 : ℤ)⟧' ≫ move (CochainComplex.Plus.ι D) _ =
    _ ≫ _ ≫ _
  rw [← assoc, ← move, step_image, ← q]
  exact raw_square U i j h F V u f.hom g.hom hf hg
end

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Additive]
    (L : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D) [L.CommShift ℤ]
    (r : Q ⋙ L ≅ F.mapCochainComplexPlus ⋙ Q)
    [NatTrans.CommShift r.inv ℤ]
    (s : ∀ i, gen D i ≅ L.obj (gen C i))

private lemma gen_square (u : 𝟙_ D ⟶ F.obj (𝟙_ C)) (hs : OnSingles F u r s)
    (i j : ℤ) (h : 1+i=j) :
    (s j).hom⟦(1 : ℤ)⟧' ≫ move L (((singleFunctors C).shiftIso 1 i j h).hom.app (𝟙_ C)) =
      ((singleFunctors D).shiftIso 1 i j h).hom.app (𝟙_ D) ≫ (s i).hom := by
  obtain ⟨f,hf,ef⟩ := hs j
  obtain ⟨g,hg,eg⟩ := hs i
  have q := move_nat r.inv (step (𝟙_ C) i j h)
  rw [move_comp, move_comp, step_Q] at q
  have z := move_map Q (plus_square (𝟙_ C) i j h F (𝟙_ D) u f.hom g.hom hf hg)
  rw [step_Q] at z
  rw [ef, eg, Functor.map_comp, assoc, q, ← assoc, z, assoc]
end

section
variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  {L : C ⥤ D} [L.CommShift ℤ] {G : D ⥤ C} [G.CommShift ℤ]
  (b : L ⊣ G) [NatTrans.CommShift b.counit ℤ]

private lemma adj_shift {X : C} {A : D} (f : L.obj X ⟶ A) :
    (b.homEquiv X A f)⟦(1 : ℤ)⟧' ≫ (G.commShiftIso (1 : ℤ)).inv.app A =
      b.homEquiv _ _ ((L.commShiftIso (1 : ℤ)).hom.app X ≫ f⟦(1 : ℤ)⟧') := by
  apply (b.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, b.homEquiv_counit, L.map_comp, assoc]
  have q := NatTrans.shift_app_comm b.counit (1 : ℤ) A
  simp only [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app,
    assoc] at q
  erw [comp_id] at q
  erw [← q, ← L.map_comp_assoc ((G.commShiftIso (1 : ℤ)).inv.app A), Iso.inv_hom_id_app, L.map_id, id_comp]
  erw [L.commShiftIso_hom_naturality_assoc, ← Functor.map_comp, ← b.homEquiv_counit,
    Equiv.symm_apply_apply]

private lemma transfer_aux {X Y : C} {U V A B : D}
    (s : U ≅ L.obj X) (t : V ≅ L.obj Y)
    (v : X⟦(1 : ℤ)⟧ ⟶ Y) (w : U⟦(1 : ℤ)⟧ ⟶ V)
    (hs : s.hom⟦(1 : ℤ)⟧' ≫ move L v = w ≫ t.hom)
    (c : U ⟶ A) (a : V ⟶ B) (d : B ⟶ A⟦(1 : ℤ)⟧)
    (hc : c⟦(1 : ℤ)⟧' = w ≫ a ≫ d) :
    (b.homEquiv _ _ (s.inv ≫ c))⟦(1 : ℤ)⟧' =
      v ≫ b.homEquiv _ _ (t.inv ≫ a) ≫ G.map d ≫ (G.commShiftIso (1 : ℤ)).hom.app A := by
  rw [← cancel_mono ((G.commShiftIso (1 : ℤ)).inv.app A), adj_shift,
    assoc, assoc, assoc, Iso.hom_inv_id_app]
  erw [comp_id]
  rw [← b.homEquiv_naturality_right,
    ← b.homEquiv_naturality_left]
  apply congrArg (b.homEquiv _ _)
  rw [Functor.map_comp, hc, ← cancel_epi ((L.commShiftIso (1 : ℤ)).inv.app X),
    Iso.inv_hom_id_app_assoc, ← cancel_epi (s.hom⟦(1 : ℤ)⟧'), ← Functor.map_comp_assoc,
    s.hom_inv_id, CategoryTheory.Functor.map_id, id_comp]
  unfold move at hs
  simp only [← assoc] at hs ⊢
  rw [hs, assoc w t.hom t.inv, t.hom_inv_id, comp_id]
end

theorem transfer (X : Scheme.{u}) (R : Type u) [Field R] :
    Specs.GeoVolumeTwo.EtaCechAdjunctionShift.transferFor X R := by
  intro _ _ _ _ S T _ b e s w hn _ _ E hE n a c hc
  obtain ⟨⟨ht,hb⟩,⟨r,hr,_,hs⟩,_⟩ := hn
  have : NatTrans.CommShift b.counit ℤ := hb.2.2.1
  have : NatTrans.CommShift r.inv ℤ := by rw [hr]; infer_instance
  exact transfer_aux b (s (↑(n+1 : ℕ))) (s n) _ _
    (gen_square (constantMod X R) _ r s (𝟙 _) hs n (↑(n+1 : ℕ)) (by omega))
    (signedClass R c) (signedClass R a) (Derived.triangle hE).mor₃ hc

end GeoVolumeTwo.EtaCechAdjunctionShift
