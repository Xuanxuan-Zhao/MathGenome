import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaConstantTensor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTotalProjection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaVectorProjection
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup GeoVolumeTwo.Etale.Cup.Classes DerivedCategory.Plus
universe u
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace GeoVolumeTwo.EtaConstantTensor
open Category
section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives D] {E : Type*} [Category* E]
  {P Z : DerivedCategory.Plus C × DerivedCategory.Plus D ⥤ E}

/-- One can test the natural comparison on actual complexes and termwise
injective representatives, simultaneously in the two variables. -/
lemma testInjective (t : P ⟶ Z)
    (h : ∀ (K : CochainComplex.Plus C) (I : CochainComplex.Plus D)
      [∀ i, Injective (I.obj.X i)], IsIso (t.app (Q.obj K, Q.obj I)))
    (V : DerivedCategory.Plus C) (M : CochainComplex.Plus D) :
    IsIso (t.app (V, Q.obj M)) := by
  have := Localization.essSurj (Q (C := C)) (CochainComplex.Plus.quasiIso C)
  obtain ⟨b,hb⟩ := M.property
  obtain ⟨I,f,_,_,hi,hI⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_mono_quasiIso_injective M.obj (b-1) b
  let L : CochainComplex.Plus D := ⟨I,b-1,hI⟩
  let g : M ⟶ L := ObjectProperty.homMk f
  have : IsIso (Q.map g) := by
    apply Localization.inverts Q (CochainComplex.Plus.quasiIso D)
    rw [CochainComplex.Plus.quasiIso_iff]
    exact inferInstanceAs (QuasiIso f)
  let e := Iso.prod (Q.objObjPreimageIso V) (asIso (Q.map g)).symm
  rw [← NatTrans.isIso_app_iff_of_iso t e]
  exact h _ L
end

section
variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {G : D ⥤ C}

/-- A criterion for the transpose to be invertible after a change of models. -/
lemma transposeIso (a : L ⊣ G) {X X' : C} {Y Y' : D}
    (i : X' ≅ X) (j : Y ≅ Y') (f : L.obj X ⟶ Y)
    (g : X' ⟶ G.obj Y') [IsIso g]
    (eq : L.map i.hom ≫ f ≫ j.hom = L.map g ≫ a.counit.app Y') :
    IsIso (a.homEquiv _ _ f) := by
  have w : i.hom ≫ a.homEquiv _ _ f ≫ G.map j.hom = g := by
    rw [← a.homEquiv_naturality_right, ← a.homEquiv_naturality_left, eq]
    exact (a.homEquiv X' Y').apply_symm_apply g
  rw [← Iso.eq_inv_comp] at w
  change _ ≫ (G.mapIso j).hom = _ at w
  rw [← Iso.eq_comp_inv] at w
  rw [w]
  infer_instance
end
def onResolutions : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (R : Type u) [Field R] [Finite R]
    [EnoughInjectives (ModuleCat.{u} R)]
    [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf X R))
    [(constantMod X R).Additive]
    (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
    (e : (Derived.derive (constantMod X R)).prod (Derived.derive (constantMod X R)) ⋙
      T.derived ≅ S.derived ⋙ Derived.derive (constantMod X R))
    (s : ∀ i, gen (ModSheaf X R) i ≅ (Derived.derive (constantMod X R)).obj (generator R i)),
    Normalized X R S T b e s →
    ∀ (K : CochainComplex.Plus (ModuleCat.{u} R)) (I : CochainComplex.Plus (ModSheaf X R))
      [∀ i, Injective (I.obj.X i)],
      IsIso ((pair b e (U := 𝟭 _) (P := Derived.derive (constantMod X R))
        (𝟙 _) b.counit).app (Q.obj K, Q.obj I))

theorem ofResolutions (h : onResolutions.{u}) :
    Specs.GeoVolumeTwo.EtaConstantTensor.comparisonIso.{u} := by
  intro X _ _ R _ _ _ _ _ _ S T _ b e s hn V G
  exact testInjective _ (h X R S T b e s hn) V (singlePlus G 0)


section
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {F : A ⥤ B} {R : B ⥤ A} {L : C ⥤ D} {G : D ⥤ C}

/-- Transport an ordinary projection isomorphism through localization.
Only the value of the right derived comparison at the target is needed. -/
lemma localizeTranspose (U : A ⥤ C) (V : B ⥤ D)
    (a : F ⊣ R) (b : L ⊣ G) (α : F ⋙ V ≅ U ⋙ L) (β : R ⋙ U ⟶ V ⋙ G)
    {X : A} {Y : B} {M : C} {N : D}
    (i : U.obj X ≅ M) (j : N ≅ V.obj Y) (f : L.obj M ⟶ N)
    (g : X ⟶ R.obj Y) [hg : IsIso g] [IsIso (β.app Y)]
    (counit : α.hom.app (R.obj Y) ≫ L.map (β.app Y) ≫ b.counit.app (V.obj Y) =
      V.map (a.counit.app Y))
    (square : α.hom.app X ≫ L.map i.hom ≫ f ≫ j.hom =
      V.map (F.map g ≫ a.counit.app Y)) :
    IsIso (b.homEquiv _ _ f) := by
  apply transposeIso b i j f (U.map g ≫ β.app Y)
  apply (cancel_epi (α.hom.app X)).mp
  have h : V.map (F.map g) ≫ α.hom.app (R.obj Y) = α.hom.app X ≫ L.map (U.map g) :=
    α.hom.naturality g
  rw [square, V.map_comp, ← counit, L.map_comp, assoc, ← assoc (α.hom.app X),
    ← h, assoc]
end

open private pair_app from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation

section
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

private abbrev both (S : C × C ⥤ C) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :=
  S.map (X := (X,Y)) (Y := (X',Y')) (f,g)

@[reassoc]
private lemma both_comp (S : C × C ⥤ C) {X X' X'' Y Y' Y'' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    both S f g ≫ both S f' g' = both S (f ≫ f') (g ≫ g') := by
  unfold both
  rw [← S.map_comp]
  rfl

variable {F : A ⥤ B} {R : B ⥤ A} {L : C ⥤ D} {G : D ⥤ C}
    {U : A ⥤ C} {V : B ⥤ D}
    {P : A × A ⥤ A} {Z : B × B ⥤ B}
    {S : C × C ⥤ C} {T : D × D ⥤ D}

/-- The adjoint of the localized pairing is the localization of the
complex-level adjoint, after the tensor and counit comparisons. -/
lemma localizeProjection (a : F ⊣ R) (b : L ⊣ G)
    (s : U.prod U ⋙ S ≅ P ⋙ U) (t : V.prod V ⋙ T ≅ Z ⋙ V)
    (r : U ⋙ L ≅ F ⋙ V) (β : R ⋙ U ⟶ V ⋙ G)
    (e : L.prod L ⋙ T ≅ S ⋙ L)
    (hc : ∀ J, r.inv.app (R.obj J) ≫ L.map (β.app J) ≫ b.counit.app (V.obj J) =
      V.map (a.counit.app J))
    (K : A) (I : B)
    (w : Z.obj (F.obj K,F.obj (R.obj I)) ≅ F.obj (P.obj (K,R.obj I)))
    (he : e.hom.app (U.obj K,U.obj (R.obj I)) =
      both T (r.hom.app K) (r.hom.app (R.obj I)) ≫
      t.hom.app (F.obj K,F.obj (R.obj I)) ≫ V.map w.hom ≫
      r.inv.app (P.obj (K,R.obj I)) ≫ L.map (s.inv.app (K,R.obj I)))
    [hI : IsIso (β.app I)] [hY : IsIso (β.app (Z.obj (F.obj K,I)))]
    (hg : IsIso (a.homEquiv _ _ (w.inv ≫ both Z (𝟙 (F.obj K)) (a.counit.app I)))) :
    IsIso ((pair b e (U := 𝟭 _) (P := L) (𝟙 _) b.counit).app (U.obj K,V.obj I)) := by
  let i := (s.app (K,R.obj I)).symm ≪≫
    S.mapIso (Iso.prod (Iso.refl (U.obj K)) (asIso (β.app I)))
  let j := T.mapIso (Iso.prod (r.app K) (Iso.refl (V.obj I))) ≪≫ t.app (F.obj K,I)
  rw [pair_app]
  refine localizeTranspose U V a b r.symm β i j _
    (a.homEquiv _ _ (w.inv ≫ both Z (𝟙 (F.obj K)) (a.counit.app I))) (hg := hg) (hc _) ?_
  have adj : ∀ {X Y} (f : F.obj X ⟶ Y),
      F.map (a.homEquiv _ _ f) ≫ a.counit.app Y = f :=
    fun f => (a.homEquiv _ _).symm_apply_apply f
  rw [adj]
  change r.inv.app (P.obj (K,R.obj I)) ≫
      L.map (s.inv.app (K,R.obj I) ≫ both S (𝟙 (U.obj K)) (β.app I)) ≫
      (e.inv.app (U.obj K,G.obj (V.obj I)) ≫
        both T (𝟙 (L.obj (U.obj K))) (b.counit.app (V.obj I))) ≫
      both T (r.hom.app K) (𝟙 (V.obj I)) ≫ t.hom.app (F.obj K,I) = _
  have en : e.hom.app (U.obj K,U.obj (R.obj I)) ≫
      L.map (both S (𝟙 (U.obj K)) (β.app I)) =
      both T (𝟙 (L.obj (U.obj K))) (L.map (β.app I)) ≫
        e.hom.app (U.obj K,G.obj (V.obj I)) := by
    have h := e.hom.naturality (X := (U.obj K,U.obj (R.obj I)))
      (Y := (U.obj K,G.obj (V.obj I))) (𝟙 _, β.app I)
    simp only [Functor.comp_map, Functor.prod_map, L.map_id] at h
    exact h.symm
  have tn : t.hom.app (F.obj K,F.obj (R.obj I)) ≫
      V.map (both Z (𝟙 (F.obj K)) (a.counit.app I)) =
      both T (𝟙 (V.obj (F.obj K))) (V.map (a.counit.app I)) ≫ t.hom.app (F.obj K,I) := by
    have h := t.hom.naturality (X := (F.obj K,F.obj (R.obj I)))
      (Y := (F.obj K,I)) (𝟙 _, a.counit.app I)
    simp only [Functor.comp_map, Functor.prod_map, V.map_id] at h
    exact h.symm
  have ce : L.map (β.app I) ≫ b.counit.app (V.obj I) =
      r.hom.app (R.obj I) ≫ V.map (a.counit.app I) := by
    rw [← hc, Iso.hom_inv_id_app_assoc]
  have : IsIso (both T (r.hom.app K) (r.hom.app (R.obj I))) :=
    inferInstanceAs (IsIso (T.mapIso (Iso.prod (r.app K) (r.app (R.obj I)))).hom)
  apply (cancel_epi (both T (r.hom.app K) (r.hom.app (R.obj I)) ≫
    t.hom.app (F.obj K,F.obj (R.obj I)) ≫ V.map w.hom)).mp
  rw [L.map_comp, V.map_comp]
  simp only [assoc]
  rw [← reassoc_of% he, reassoc_of% en, Iso.hom_inv_id_app_assoc,
    ← V.map_comp_assoc, w.hom_inv_id, V.map_id, id_comp, tn]
  simp only [both_comp_assoc, id_comp]
  erw [comp_id, comp_id, ce]
end


/-- On injective representatives the constant tensor of each term is
acyclic for sections. The underived comparison is an isomorphism on
every total diagonal, and localization gives the specified pairing. -/
theorem onInjectives : onResolutions.{u} := by
  intro X _ _ R _ _ _ _ _ _ S T _ b e s hn K I _
  obtain ⟨⟨ht,hb⟩,⟨r,hr,hi,_⟩,_⟩ := hn
  let F := constantMod X R
  let H := Derived.sections (ModuleCat.{u} R) X
  let a : F ⊣ H := constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) ht
  obtain ⟨v,w,hv,hw,he⟩ := hi K (H.mapCochainComplexPlus.obj I)
  obtain ⟨htensor,hvec⟩ := EtaVectorProjection.vectorProjection X R
  have hm : ∀ (M : ModuleCat.{u} R) (J : ModSheaf X R) [Injective J],
      IsIso (constantTensor X R M (H.obj J)) := fun M J _ => htensor M _
  have ht' : ∀ (M : ModuleCat.{u} R) (J : ModSheaf X R) [Injective J],
      IsIso (a.homEquiv _ _ (inv (constantTensor X R M (H.obj J)) ≫
        (MonoidalCategory.tensorHom (𝟙 (F.obj M)) (a.counit.app J)))) := by
    intro M J _
    rw [MonoidalCategory.id_tensorHom]
    exact (hvec ht M J).2
  obtain ⟨hY,hg⟩ := EtaTotalProjection.totalProjection X R ht (hm := hm)
    (fun M J _ => (hvec ht M J).1) ht' S T K I v w hv hw
  have hI := EtaDerived.unitIso H I
  refine localizeProjection (EtaDerived.complexAdj a) b S.comparison T.comparison r
    H.rightDerivedFunctorPlusUnit e ?_ K I w he (hI := hI) (hY := hY) hg
  · intro J
    rw [hr]
    exact hb.2.2.2 J

theorem comparisonIso : Specs.GeoVolumeTwo.EtaConstantTensor.comparisonIso.{u} :=
  ofResolutions onInjectives

end GeoVolumeTwo.EtaConstantTensor
