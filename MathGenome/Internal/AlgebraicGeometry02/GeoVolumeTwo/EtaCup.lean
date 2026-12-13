import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCup
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupSigned
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupUnit
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupAssoc
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup GeoVolumeTwo.Etale.Cup.Classes DerivedCategory.Plus
open HomologicalComplex Functor.LaxMonoidal Category
universe u
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace GeoVolumeTwo.EtaCup
open private ι_comparisonX comparisonIso constMonoidal pair_app brNat boundedBr
  formula compB compD swapD derivedBr from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
namespace Transfer
open private liftIso lift_app boundIso boundIso_app uIso single_f sigma transferD
  from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupSigned

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalPreadditive C] [MonoidalPreadditive D]
    [HasCoproducts.{0} C] [HasCoproducts.{0} D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [PreservesColimitsOfSize.{0,0} F]
    (S : Descent C) (T : Descent D)
    (L : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (r : Q ⋙ L ≅ F.mapCochainComplexPlus ⋙ Q)

lemma induced : Induced F S T (μ F) r (liftIso F S T L r) := by
  intro X Y
  exact ⟨comparisonIso F X.obj Y.obj, (boundIso F S T).app (X,Y),
    ι_comparisonX F X.obj Y.obj, boundIso_app F S T X Y, lift_app F S T L r X Y⟩

lemma onSingles : OnSingles F (ε F) r (uIso F L r) :=
  fun i => ⟨sigma F i, single_f F i, rfl⟩
end
end Transfer

open private Transfer.liftIso Transfer.uIso Transfer.transferD from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupSigned

theorem pullComparison : Specs.GeoVolumeTwo.EtaCup.pullComparison.{u} := by
  intro X Y f R _ _ _ c s _ _ _ _ T U
  let F := inverseImage (ModuleCat.{u} R) f
  have := s.add f
  have : F.IsLeftAdjoint := (s.adj f).isLeftAdjoint
  let : F.Monoidal := Pull.inverseMonoidal R c f (s.adj f)
  have := (s.law f).1
  let r := (asIso F.rightDerivedFunctorPlusUnit).symm
  exact ⟨inferInstance, r, Transfer.liftIso F T U (s.pull f) r, rfl,
    Transfer.induced F T U (s.pull f) r⟩

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] [EnoughInjectives D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
    (a : F ⊣ G) (b : Derived.derive F ⊣ Derived.derive G)

/-- On a map between complexes, underived adjunction followed by the
comparison to the right derived functor agrees with derived adjunction. -/
lemma transposeComplex (hb : Derived.compatible a b)
    (P : CochainComplex.Plus C) (U : CochainComplex.Plus D)
    (m : F.mapCochainComplexPlus.obj P ⟶ U) :
    F.rightDerivedFunctorPlusUnit.app P ≫
      (b.homEquiv _ _).symm (Q.map ((EtaDerived.complexAdj a).homEquiv _ _ m) ≫
        G.rightDerivedFunctorPlusUnit.app U) = Q.map m := by
  let v := (EtaDerived.complexAdj a).homEquiv _ _ m
  have hv : F.mapCochainComplexPlus.map v ≫ a.counit.mapCochainComplexPlus.app U = m :=
    ((EtaDerived.complexAdj a).homEquiv _ _).symm_apply_apply m
  have n := F.rightDerivedFunctorPlusUnit.naturality v
  simp only [Functor.comp_map] at n
  rw [Adjunction.homEquiv_counit, Functor.map_comp, assoc, ← assoc, ← n, assoc,
    hb.2.2.2 U, ← Q.map_comp, hv]

omit [EnoughInjectives C] [EnoughInjectives D] in
private lemma adjointComponent (P : C) (U : D) (i : ℤ)
    (m : F.mapCochainComplexPlus.obj (singlePlus P i) ⟶ singlePlus U i) :
    (singleObjXSelf (.up ℤ) i P).inv ≫
        ((EtaDerived.complexAdj a).homEquiv _ _ m).hom.f i ≫
        G.map (singleObjXSelf (.up ℤ) i U).hom =
      a.homEquiv _ _ (F.map (singleObjXSelf (.up ℤ) i P).inv ≫ m.hom.f i ≫
        (singleObjXSelf (.up ℤ) i U).hom) := by
  rw [Adjunction.homEquiv_unit]
  change _ ≫ (a.unit.app _ ≫ G.map (m.hom.f i)) ≫ _ = _
  erw [assoc, ← assoc, a.unit.naturality (singleObjXSelf (.up ℤ) i P).inv, Adjunction.homEquiv_unit]
  simp only [Functor.comp_map, Functor.map_comp, assoc]

variable [MonoidalCategory C] [MonoidalCategory D]

/-- A class transposing to the identity of the unit is represented by the
underived section, using the very same unit comparison in degree zero. -/
private lemma unitRepresentative (hb : Derived.compatible a b)
    (u : 𝟙_ D ≅ F.obj (𝟙_ C))
    (r : Q ⋙ Derived.derive F ≅ F.mapCochainComplexPlus ⋙ Q)
    (hr : r.inv = F.rightDerivedFunctorPlusUnit)
    (s : ∀ i, gen D i ≅ (Derived.derive F).obj (gen C i))
    (hs : OnSingles F u.hom r s)
    (w : gen C 0 ⟶ (Derived.derive G).obj (gen D 0))
    (hw : (s 0).hom ≫ (b.homEquiv _ _).symm w = 𝟙 _) :
    ∃ v : singlePlus (𝟙_ C) 0 ⟶ G.mapCochainComplexPlus.obj (singlePlus (𝟙_ D) 0),
      (singleObjXSelf (.up ℤ) 0 (𝟙_ C)).inv ≫ v.hom.f 0 ≫
        G.map (singleObjXSelf (.up ℤ) 0 (𝟙_ D)).hom = a.homEquiv _ _ u.inv ∧
      w = Q.map v ≫ G.rightDerivedFunctorPlusUnit.app (singlePlus (𝟙_ D) 0) := by
  obtain ⟨σ,hσ,h⟩ := hs 0
  refine ⟨(EtaDerived.complexAdj a).homEquiv _ _ σ.inv, ?_, ?_⟩
  · rw [adjointComponent]
    apply congrArg (a.homEquiv (𝟙_ C) (𝟙_ D))
    apply (cancel_epi u.hom).mp
    have hσ' : σ.hom.hom.f 0 ≫ σ.inv.hom.f 0 = 𝟙 _ :=
      congrArg (fun f => f.hom.f 0) σ.hom_inv_id
    erw [← assoc, ← hσ, assoc, ← assoc (σ.hom.hom.f 0), hσ', id_comp (singleObjXSelf (.up ℤ) 0 (𝟙_ D)).hom,
      (singleObjXSelf (.up ℤ) 0 (𝟙_ D)).inv_hom_id, Iso.hom_inv_id]
  · apply (b.homEquiv _ _).symm.injective
    apply (cancel_epi (s 0).hom).mp
    erw [hw, h, hr, assoc, transposeComplex a b hb _ _ σ.inv, ← Q.map_comp, σ.hom_inv_id, Q.map_id]
    rfl
end

private lemma unitSection (X : Scheme.{u}) (R : Type u) [Field R]
    [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf X R)) [(constantMod X R).Additive]
    (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
    (e : (Derived.derive (constantMod X R)).prod (Derived.derive (constantMod X R)) ⋙
      T.derived ≅ S.derived ⋙ Derived.derive (constantMod X R))
    (s : ∀ i, gen (ModSheaf X R) i ≅ (Derived.derive (constantMod X R)).obj (generator R i))
    (h : Normalized X R S T b e s)
    (w : generator R 0 ⟶ (Derived.RGamma (ModuleCat.{u} R) X).obj (gen (ModSheaf X R) 0))
    (hw : transpose R b s w = 𝟙 _) : SectionOne X R w := by
  obtain ⟨⟨ht,hb⟩,⟨r,hr,_,hs⟩,_⟩ := h
  let a : constantMod X R ⊣ Derived.sections (ModuleCat.{u} R) X :=
    constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) ht
  obtain ⟨v,hv,hv'⟩ := unitRepresentative a b hb (Iso.refl _) r hr s hs w hw
  refine ⟨v,hv.trans ?_,hv'⟩
  erw [Iso.refl_inv, Adjunction.homEquiv_id]
  unfold a constantSheafAdj
  rw [Adjunction.comp_unit_app, constantPresheafAdj_unit_app]
  erw [id_comp]
  rfl


section
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
    [MonoidalPreadditive D] [HasCoproducts.{0} D] [BraidedCategory D]
    (R : Type u) [Field R] (S : Descent (ModuleCat.{u} R)) (T : Descent D)
    {L : DerivedCategory.Plus (ModuleCat.{u} R) ⥤ DerivedCategory.Plus D}
    {G : DerivedCategory.Plus D ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    [L.Additive] (b : L ⊣ G) (e : L.prod L ⋙ T.derived ≅ S.derived ⋙ L)
    (s : ∀ i, gen D i ≅ L.obj (generator R i))

private lemma assemble
    [pl : ∀ X, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X)]
    [pr : ∀ X, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]
    [cl : ∀ M : D, PreservesColimitsOfSize.{0,0} (tensorLeft M)]
    [cr : ∀ M : D, PreservesColimitsOfSize.{0,0} (tensorRight M)]
    (hc : Compatible T R S e s) :
    ∃ w, Laws R S T b e s w := by
  have ht (i j : ℤ) (K M : DerivedCategory.Plus D)
      (f : generator R i ⟶ G.obj K) (g : generator R j ⟶ G.obj M) :
      transpose R b s (cupHom R S (pair b e b.counit b.counit) i j f g) =
        multiply T (transpose R b s f) (transpose R b s g) :=
    Classes.transpose_mul T R S b e s hc f g
  obtain ⟨l,r,hl,_,hr,_,hu⟩ := EtaCupUnit.unitLaws.{u} T
  obtain ⟨w,hw,hw'⟩ := hu R S b e s hc ht
  obtain ⟨a,d,ha,hd,_,_,h⟩ := derivedAssoc.{u} D T
  exact ⟨w, cohomologyNatural R S (pair b e b.counit b.counit), ht, hw,
    ⟨pl,pr,l,r,hl,hr,hw'⟩, ⟨cl,cr,a,d,ha,hd,h R S b e s hc ht⟩,
    derivedBr _ T, ⟨brNat _, boundedBr _ T, fun X Y => formula _ X.obj Y.obj,
      compB _ T, compD _ T, swapD _ T⟩, Classes.signedH T R S b e s hc⟩
end

theorem cupLaws : Specs.GeoVolumeTwo.EtaCup.cupLaws.{u} := by
  intro X R _ _ _ _ _ _ S T
  let F := constantMod X R
  let a : F ⊣ Derived.sections (ModuleCat.{u} R) X :=
    constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) (topTerminal X)
  have : F.IsLeftAdjoint := a.isLeftAdjoint
  have : PreservesFiniteLimits F := by
    unfold F constantMod constantSheaf
    infer_instance
  have add := EtaDerived.additiveLex F
  let : F.Monoidal := by
    letI := constMonoidal X.Etaleᵒᵖ (ModuleCat.{u} R)
    unfold F constantMod constantSheaf
    infer_instance
  obtain ⟨b,hb⟩ := EtaDerived.liftAdj a
  have := hb.1
  let r := (asIso F.rightDerivedFunctorPlusUnit).symm
  let e := Transfer.liftIso F S T (Derived.derive F) r
  let s := Transfer.uIso F (Derived.derive F) r
  have hc : Compatible T R S e s := Transfer.transferD F S T (Derived.derive F) r
  have he : ε F = 𝟙 (𝟙_ (ModSheaf X R)) := by
    change 𝟙 _ ≫ (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).map
      (𝟙 (𝟙_ (X.Etaleᵒᵖ ⥤ ModuleCat.{u} R))) = _
    rw [CategoryTheory.Functor.map_id, id_comp]
    rfl
  have hn : Normalized X R S T b e s := by
    refine ⟨⟨topTerminal X,hb⟩, ⟨r, rfl, ?_, ?_⟩, hc⟩
    · exact Transfer.induced F S T (Derived.derive F) r
    · have h := Transfer.onSingles F (Derived.derive F) r
      rw [he] at h
      exact h
  have pl := (EtaCupUnit.sheafPreservation X R).1
  have pr := (EtaCupUnit.sheafPreservation X R).2
  have cl : ∀ M : ModSheaf X R, PreservesColimitsOfSize.{0,0} (tensorLeft M) :=
    fun M => (sheafColimits X R M).1
  have cr : ∀ M : ModSheaf X R, PreservesColimitsOfSize.{0,0} (tensorRight M) :=
    fun M => (sheafColimits X R M).2
  obtain ⟨w,hw⟩ := assemble R S T b e s hc
  exact ⟨add,b,e,s,w,hn,unitSection X R S T b e s hn w hw.2.2.1,hw⟩

theorem cupExists : Specs.GeoVolumeTwo.EtaCup.cupExists.{u} := by
  intro X R _ _
  have inj := EtaDerived.systems.2.2.1 R
  obtain ⟨S⟩ := vectorDescent R
  obtain ⟨m,h,⟨T⟩⟩ := sheafDescent X R
  exact ⟨inferInstance, inj, m, h, S, T, cupLaws X R S T⟩


section
variable {A B D : Type*} [Category* A] [Category* B] [Category* D] [Abelian D]
    [MonoidalCategory D] [MonoidalPreadditive D] [HasCoproducts.{0} D]
    (R : Type u) [Field R] (S : Descent (ModuleCat.{u} R)) (T : Descent D)
    {L : DerivedCategory.Plus (ModuleCat.{u} R) ⥤ DerivedCategory.Plus D}
    {G : DerivedCategory.Plus D ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    (b : L ⊣ G) (e : L.prod L ⋙ T.derived ≅ S.derived ⋙ L)
    {U : A ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    {V : B ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    {P : A ⥤ DerivedCategory.Plus D} {Z : B ⥤ DerivedCategory.Plus D}
    (p : U ⋙ L ⟶ P) (q : V ⋙ L ⟶ Z)

/-- Transposing each factor and then cupping gives the exterior map
already on the derived tensor, before taking cohomology. -/
lemma pairAfter (K : A) (M : B) :
    (pair b e p q).app (K,M) =
      S.derived.map (X := (U.obj K,V.obj M)) (Y := (G.obj (P.obj K),G.obj (Z.obj M)))
        (b.homEquiv _ _ (p.app K), b.homEquiv _ _ (q.app M)) ≫
      (pair b e b.counit b.counit).app (P.obj K,Z.obj M) := by
  rw [pair_app, pair_app, ← b.homEquiv_naturality_left]
  apply congrArg (b.homEquiv _ _)
  have h := e.inv.naturality (X := (U.obj K,V.obj M)) (Y := (G.obj (P.obj K),G.obj (Z.obj M)))
    (b.homEquiv _ _ (p.app K), b.homEquiv _ _ (q.app M))
  simp only [Functor.comp_map, Functor.prod_map] at h
  rw [← assoc, h, assoc, ← T.derived.map_comp]
  have fac {I J} (f : L.obj I ⟶ J) :
      L.map (b.homEquiv _ _ f) ≫ b.counit.app J = f :=
    (b.homEquiv _ _).symm_apply_apply f
  simp only [prod_comp, fac]

lemma afterPullback : AfterPullback R S T b e p q := by
  refine ⟨pair_app b e p q, cohomologyNatural R S (pair b e p q), ?_⟩
  intro i j K M f g
  unfold cupHom
  rw [pairAfter R S T b e p q, ← S.derived.map_comp_assoc]
  rfl
end

private lemma globalOnSections {X Z : Scheme.{u}} (p : Z ⟶ X) (R : Type u) [Field R]
    (c : continuousChange.{u}) :
    OnSections p R c (EtaDerived.globalIso (ModuleCat.{u} R) c p) := by
  refine ⟨topTerminal Z, fun M => ?_⟩
  rfl

theorem exteriorCup : Specs.GeoVolumeTwo.EtaCup.exteriorCup.{u} := by
  intro X Y Z p q R _ _ _ _ _ _ S T c s _ _ _ a b d e
  have := s.inj p
  have := s.inj q
  let i := EtaDerived.globalIso (ModuleCat.{u} R) c p
  let j := EtaDerived.globalIso (ModuleCat.{u} R) c q
  refine ⟨i,j,(EtaDerived.compIso i).1,(EtaDerived.compIso j).1,
    globalOnSections p R c, globalOnSections q R c, ?_⟩
  intro l r
  exact afterPullback R S T d e (pulledCounit a l) (pulledCounit b r)

end GeoVolumeTwo.EtaCup
end
