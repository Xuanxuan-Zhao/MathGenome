import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLowEdge
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaDerived
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSlice
import Mathlib.CategoryTheory.Sites.LocallyBijective

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus Opposite
universe u
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaSlice
open Etale.Slice
open CategoryTheory.Functor
universe v w
section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (i : ℤ)

def rawIso :
    (F ⋙ G).mapCochainComplexPlus ⋙ Q ⋙ homologyFunctor E i ≅
      F.mapCochainComplexPlus ⋙ Q ⋙ homologyFunctor D i ⋙ G :=
  isoWhiskerLeft (F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι D)
    ((isoWhiskerLeft (G.mapHomologicalComplex _) (DerivedCategory.homologyFunctorFactors E i)) ≪≫
      (isoWhiskerLeft (HomologicalComplex.shortComplexFunctor D (.up ℤ) i)
        (ShortComplex.homologyFunctorIso G)) ≪≫
      isoWhiskerRight (DerivedCategory.homologyFunctorFactors D i).symm G)

def postIso : derive (F ⋙ G) ⋙ homologyFunctor E i ≅ derive F ⋙ homologyFunctor D i ⋙ G := by
  have := EtaDerived.postDerived (F ⋙ G) (homologyFunctor E i)
  have := EtaDerived.postDerived F (homologyFunctor D i ⋙ G)
  exact Functor.rightDerivedNatIso _ _
    (whiskerRight (F ⋙ G).rightDerivedFunctorPlusUnit (homologyFunctor E i) ≫ (Functor.associator _ _ _).hom)
    (whiskerRight F.rightDerivedFunctorPlusUnit (homologyFunctor D i ⋙ G) ≫ (Functor.associator _ _ _).hom)
    (CochainComplex.Plus.quasiIso C) (rawIso F G i)

@[reassoc]
lemma post_unit (K : CochainComplex.Plus C) :
    (homologyFunctor E i).map ((F ⋙ G).rightDerivedFunctorPlusUnit.app K) ≫
      (postIso F G i).hom.app (Q.obj K) =
    (rawIso F G i).hom.app K ≫
      G.map ((homologyFunctor D i).map (F.rightDerivedFunctorPlusUnit.app K)) := by
  have := EtaDerived.postDerived (F ⋙ G) (homologyFunctor E i)
  have := EtaDerived.postDerived F (homologyFunctor D i ⋙ G)
  have h := Functor.rightDerivedNatTrans_app
    (derive (F ⋙ G) ⋙ homologyFunctor E i) (derive F ⋙ homologyFunctor D i ⋙ G)
    (whiskerRight (F ⋙ G).rightDerivedFunctorPlusUnit (homologyFunctor E i) ≫ (Functor.associator _ _ _).hom)
    (whiskerRight F.rightDerivedFunctorPlusUnit (homologyFunctor D i ⋙ G) ≫ (Functor.associator _ _ _).hom)
    (CochainComplex.Plus.quasiIso C) (rawIso F G i).hom K
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Category.comp_id] at h
  exact h

variable {G} {G' : D ⥤ E} [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']

omit [EnoughInjectives C] in
lemma raw_natural (t : G ⟶ G') (K : CochainComplex.Plus C) :
    (homologyFunctor E i).map (Q.map ((whiskerLeft F t).mapCochainComplexPlus.app K)) ≫
      (rawIso F G' i).hom.app K =
    (rawIso F G i).hom.app K ≫
      t.app ((homologyFunctor D i).obj (Q.obj (F.mapCochainComplexPlus.obj K))) := by
  let M := (F.mapCochainComplexPlus.obj K).obj
  let f := (t.mapHomologicalComplex (.up ℤ)).app M
  simp only [rawIso, Iso.trans_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom,
    whiskerLeft_app, Iso.symm_hom]
  have h := (DerivedCategory.homologyFunctorFactors E i).hom.naturality f
  erw [reassoc_of% h, Category.assoc, Category.assoc,
    t.naturality ((DerivedCategory.homologyFunctorFactors D i).inv.app M)]
  have ht := t.app_homology (M.sc i)
  erw [ht, Category.assoc _ _ (G'.map _), ((M.sc i).mapHomologyIso G).hom_inv_id_assoc]
  rw [Category.assoc]
  rfl

lemma post_natural (t : G ⟶ G') (X : DerivedCategory.Plus C) :
    (homologyFunctor E i).map ((whiskerLeft F t).rightDerivedFunctorPlus.app X) ≫
      (postIso F G' i).hom.app X =
    (postIso F G i).hom.app X ≫
      t.app ((homologyFunctor D i).obj ((derive F).obj X)) := by
  suffices whiskerRight (whiskerLeft F t).rightDerivedFunctorPlus (homologyFunctor E i) ≫
      (postIso F G' i).hom = (postIso F G i).hom ≫ whiskerLeft (derive F ⋙ homologyFunctor D i) t by
    exact NatTrans.congr_app this X
  have := EtaDerived.postDerived (F ⋙ G) (homologyFunctor E i)
  apply Functor.rightDerived_ext _
    (whiskerRight (F ⋙ G).rightDerivedFunctorPlusUnit (homologyFunctor E i) ≫ (Functor.associator _ _ _).hom)
    (CochainComplex.Plus.quasiIso C)
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, associator_hom_app, Category.comp_id,
    Functor.comp_obj, post_unit_assoc]
  rw [← map_comp_assoc, NatTrans.rightDerivedFunctorPlus_fac_app, map_comp, Category.assoc,
    post_unit, ← Category.assoc, raw_natural, Category.assoc, t.naturality]
end

theorem exactPost : Specs.GeoVolumeTwo.EtaSlice.exactPost.{u,v,w} := by
  intro C D E _ _ _ _ _ _ _ F _ G _ _ _ i
  refine ⟨postIso F G i, fun K => ?_⟩
  have := EtaDerived.postDerived (F ⋙ G) (homologyFunctor E i)
  have := EtaDerived.postDerived F (homologyFunctor D i ⋙ G)
  have h := Functor.rightDerivedNatTrans_app
    (derive (F ⋙ G) ⋙ homologyFunctor E i) (derive F ⋙ homologyFunctor D i ⋙ G)
    (whiskerRight (F ⋙ G).rightDerivedFunctorPlusUnit (homologyFunctor E i) ≫ (Functor.associator _ _ _).hom)
    (whiskerRight F.rightDerivedFunctorPlusUnit (homologyFunctor D i ⋙ G) ≫ (Functor.associator _ _ _).hom)
    (CochainComplex.Plus.quasiIso C) (rawIso F G i).hom K
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Category.comp_id, rawIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Category.assoc] at h
  exact h

section
variable {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
  [Abelian C] [Abelian D] [Abelian E] [Abelian B]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
  {F : C ⥤ D} {G : D ⥤ E} {J : C ⥤ E} [F.Additive] [G.Additive] [J.Additive]

variable {H : E ⥤ B} {I : D ⥤ B} {M M' : C ⥤ B}
    [H.Additive] [I.Additive] [M.Additive] [M'.Additive]

/-- Derive the restriction square by checking its two composites after precomposition with the right derived functor unit. -/
lemma derivedRestriction (e : J ⟶ F ⋙ G) (d : G ⋙ H ≅ I) (b : J ⋙ H ≅ M) (a : F ⋙ I ≅ M')
    (t : M ⟶ M') (r : derive J ⟶ derive F ⋙ derive G)
    (hr : ∀ K : CochainComplex.Plus C,
      J.rightDerivedFunctorPlusUnit.app K ≫ r.app (Q.obj K) =
      Q.map (e.mapCochainComplexPlus.app K) ≫
        G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
          (derive G).map (F.rightDerivedFunctorPlusUnit.app K))
    (h : ∀ X, b.inv.app X ≫ H.map (e.app X) =
      t.app X ≫ a.inv.app X ≫ d.inv.app (F.obj X)) (X : DerivedCategory.Plus C) :
    (comparison b).app X ≫ (derive H).map (r.app X) =
    t.rightDerivedFunctorPlus.app X ≫ (comparison a).app X ≫
      (comparison d).app ((derive F).obj X) := by
  suffices comparison b ≫ whiskerRight r (derive H) ≫ (Functor.associator _ _ _).hom =
      t.rightDerivedFunctorPlus ≫ comparison a ≫ whiskerLeft (derive F) (comparison d) by
    simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
      associator_hom_app, Category.comp_id] using NatTrans.congr_app this X
  apply Functor.rightDerived_ext _ M.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso C)
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
    Category.comp_id, EtaDerived.comparison_app_assoc, NatTrans.rightDerivedFunctorPlus_fac_app_assoc]
  rw [← (derive H).map_comp (J.rightDerivedFunctorPlusUnit.app K) (r.app (Q.obj K)), hr]
  simp only [Functor.map_comp]
  have hn := H.rightDerivedFunctorPlusUnit.naturality (e.mapCochainComplexPlus.app K)
  have hd := (comparison d).naturality (F.rightDerivedFunctorPlusUnit.app K)
  simp only [Functor.comp_map, Functor.comp_obj] at hn hd
  rw [← reassoc_of% hn, hd, EtaDerived.comparison_app_assoc]
  simp only [← Functor.map_comp_assoc]
  have hh : b.inv.mapCochainComplexPlus.app K ≫
      H.mapCochainComplexPlus.map (e.mapCochainComplexPlus.app K) =
      t.mapCochainComplexPlus.app K ≫ a.inv.mapCochainComplexPlus.app K ≫
        d.inv.mapCochainComplexPlus.app (F.mapCochainComplexPlus.obj K) := by
    ext n
    exact h (K.obj.X n)
  rw [hh]
  rfl
end
section
variable {B C : Type*} [Category* B] [Category* C] [Abelian B] [Abelian C]
    [EnoughInjectives B] [EnoughInjectives C] {L : B ⥤ C} {R : C ⥤ B}
    [L.Additive] [R.Additive]

lemma unitLaw (a : L ⊣ R) (b : derive L ⊣ derive R) (hc : compatible a b)
    (K : CochainComplex.Plus B) :
    Q.map (a.unit.mapCochainComplexPlus.app K) ≫
      R.rightDerivedFunctorPlusUnit.app (L.mapCochainComplexPlus.obj K) ≫
      (derive R).map (L.rightDerivedFunctorPlusUnit.app K) = b.unit.app (Q.obj K) := by
  apply (b.homEquiv _ _).symm.injective
  have := hc.1
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, map_comp, map_comp,
    Category.assoc, Category.assoc, Adjunction.counit_naturality]
  erw [b.left_triangle_components]
  rw [← cancel_epi (L.rightDerivedFunctorPlusUnit.app K)]
  have hn := L.rightDerivedFunctorPlusUnit.naturality (a.unit.mapCochainComplexPlus.app K)
  erw [← reassoc_of% hn]
  erw [reassoc_of% (hc.2.2.2 (L.mapCochainComplexPlus.obj K)), ← Category.assoc, ← Q.map_comp]
  have eq : L.mapCochainComplexPlus.map (a.unit.mapCochainComplexPlus.app K) ≫
      a.counit.mapCochainComplexPlus.app (L.mapCochainComplexPlus.obj K) = 𝟙 _ :=
    (EtaDerived.complexAdj a).left_triangle_components K
  erw [eq, map_id, Category.id_comp, Category.comp_id]
end
section
open Low
variable {C D E : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D] [Category.{u+1} E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
  {F : C ⥤ D} {G : D ⥤ E} {J : C ⥤ E} [F.Additive] [G.Additive] [J.Additive]

def liftRes (e : J ⟶ F ⋙ G) : derive J ⟶ derive F ⋙ derive G :=
  e.rightDerivedFunctorPlus ≫ comparison (F := F) (G := G) (Iso.refl _)

omit [EnoughInjectives E] in
lemma liftRes_unit (e : J ⟶ F ⋙ G) (K : CochainComplex.Plus C) :
    J.rightDerivedFunctorPlusUnit.app K ≫ (liftRes e).app (Q.obj K) =
      Q.map (e.mapCochainComplexPlus.app K) ≫
        G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
          (derive G).map (F.rightDerivedFunctorPlusUnit.app K) := by
  simp only [liftRes, NatTrans.comp_app, NatTrans.rightDerivedFunctorPlus_fac_app_assoc,
    EtaDerived.comparison_app, Iso.refl_inv, NatTrans.mapCochainComplexPlus_id, NatTrans.id_app,
    map_id, Category.id_comp]

variable {L : E ⥤ D} [L.Additive] (a : L ⊣ G) (b : derive L ⊣ derive G)
    (hc : compatible a b)

include hc in
lemma adjOnComplex {K : CochainComplex.Plus E} {M : CochainComplex.Plus D}
    (f : L.mapCochainComplexPlus.obj K ⟶ M) :
    letI := hc.1
    b.homEquiv _ _ (inv (L.rightDerivedFunctorPlusUnit.app K) ≫ Q.map f) =
      Q.map ((EtaDerived.complexAdj a).homEquiv K M f) ≫ G.rightDerivedFunctorPlusUnit.app M := by
  have := hc.1
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← unitLaw a b hc K,
    map_comp, map_comp, Category.assoc, Category.assoc, ← map_comp_assoc,
    IsIso.hom_inv_id, map_id, Category.id_comp]
  erw [← G.rightDerivedFunctorPlusUnit.naturality f]
  rw [Category.assoc]
  rfl

def singleMove (F : C ⥤ D) [F.Additive] (X : C) :
    F.mapCochainComplexPlus.obj (stalkComplex X) ≅ stalkComplex (F.obj X) :=
  ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app X)

include a in
omit [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E] in
lemma complexRes (e : J ⟶ F ⋙ G) (X : C) (f : L.obj (J.obj X) ⟶ F.obj X)
    (h : e.app X = a.homEquiv _ _ f) :
    e.mapCochainComplexPlus.app (stalkComplex X) ≫
      G.mapCochainComplexPlus.map (singleMove F X).hom =
    (singleMove J X).hom ≫ (EtaDerived.complexAdj a).homEquiv _ _
      ((singleMove L (J.obj X)).hom ≫
        (ObjectProperty.homMk ((CochainComplex.singleFunctor D 0).map f) :
          stalkComplex (L.obj (J.obj X)) ⟶ stalkComplex (F.obj X))) := by
  rw [Adjunction.homEquiv_unit]
  ext i
  by_cases hi : i = 0
  · subst i
    change e.app X ≫ G.map (((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X).f 0) =
      ((HomologicalComplex.singleMapHomologicalComplex J (.up ℤ) 0).hom.app X).f 0 ≫
      a.unit.app _ ≫ G.map (((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app _).f 0 ≫
        ((HomologicalComplex.single D (.up ℤ) 0).map f).f 0)
    simp [HomologicalComplex.single_map_f_self, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq, h, Adjunction.homEquiv_unit]
    erw [map_id, map_id, Category.id_comp, Category.id_comp]
  · apply IsZero.eq_of_src
    exact J.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)

include hc in
lemma singleRes (hJ : IsIso J.rightDerivedFunctorPlusUnit) (hF : IsIso F.rightDerivedFunctorPlusUnit)
    (e : J ⟶ F ⋙ G) (X : C) (f : L.obj (J.obj X) ⟶ F.obj X)
    (h : e.app X = a.homEquiv _ _ f) :
    (liftRes e).app (one X) ≫ (derive G).map (onSingle F hF X).hom =
    (onSingle J hJ X).hom ≫ b.homEquiv _ _
      ((onSingle L hc.1 (J.obj X)).hom ≫ (singleFunctor _ 0).map f) := by
  have := hc.1
  let m : stalkComplex (L.obj (J.obj X)) ⟶ stalkComplex (F.obj X) :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor D 0).map f)
  rw [← cancel_epi (J.rightDerivedFunctorPlusUnit.app (stalkComplex X))]
  change _ ≫ (liftRes e).app (Q.obj (stalkComplex X)) ≫ _ =
    _ ≫ _ ≫ b.homEquiv _ _ ((_ ≫ Q.map (singleMove L (J.obj X)).hom) ≫ Q.map m)
  rw [← Category.assoc, liftRes_unit, Category.assoc, Category.assoc,
    Category.assoc _ (Q.map _) (Q.map _), ← Q.map_comp]
  erw [adjOnComplex a b hc ((singleMove L (J.obj X)).hom ≫ m)]
  unfold onSingle
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Functor.mapIso_hom, Category.assoc,
    IsIso.hom_inv_id_assoc, ← map_comp, IsIso.hom_inv_id_assoc]
  erw [← G.rightDerivedFunctorPlusUnit.naturality (singleMove F X).hom,
    Functor.comp_map, ← Q.map_comp_assoc, complexRes a e X f h, Q.map_comp, Category.assoc]
  rfl
end
section
variable (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
    [HasColimitsOfSize.{u,u} A]
    {X Y : Scheme.{u}}

def siteAdj {B C : Scheme.{u}} (i : B ⟶ C) [hi : Etale i] : post i ⊣ change i :=
  MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ i hi trivial

def resAdj (c : continuousChange.{u}) {B C : Scheme.{u}} (i : B ⟶ C) [Etale i] :
    restrict A EtaImages.continuity.2 i ⊣ direct A c i :=
  letI := c i
  letI := EtaImages.continuity.2 i
  (siteAdj i).sheafPushforwardContinuous B.smallEtaleTopology C.smallEtaleTopology

variable (c : continuousChange.{u}) (s : Derived.System A c)

def diagObj (U : X.Etale) : identityObject U.left ⟶ (change U.hom).obj U :=
  MorphismProperty.Over.homMk (pullback.lift (𝟙 _) (𝟙 _) rfl)
    (pullback.lift_snd _ _ _)

/-- Evaluate the inverse-image unit on the diagonal section of the self-pullback. -/
def evalMap (U : X.Etale) (F : Sh X A) :
    F.obj.obj (op U) ⟶ (Derived.sections A U.left).obj ((inverseImage A U.hom).obj F) :=
  ((s.adj U.hom).unit.app F).hom.app (op U) ≫
    ((inverseImage A U.hom).obj F).obj.map (diagObj U).op

lemma evalMap_iso (U : X.Etale) (F : Sh X A) : IsIso (evalMap A c s U F) := by
  have hu : Etale U.hom := U.prop
  let b := (s.adj U.hom).leftAdjointUniq (resAdj A c U.hom)
  let V := (post U.hom).obj (identityObject U.left)
  let e : V ≅ U := MorphismProperty.Over.isoMk (Iso.refl U.left) (by
    change 𝟙 U.left ≫ U.hom = 𝟙 U.left ≫ U.hom
    rfl)
  have h : evalMap A c s U F ≫ (Derived.sections A U.left).map (b.hom.app F) =
      F.obj.map e.hom.op := by
    unfold evalMap
    change (_ ≫ _) ≫ (b.hom.app F).hom.app _ = _
    rw [Category.assoc, (b.hom.app F).hom.naturality, ← Category.assoc]
    have he := congrArg (fun t => t.hom.app (op U))
      ((s.adj U.hom).unit_leftAdjointUniq_hom_app (resAdj A c U.hom) F)
    refine (congrArg (fun x => x ≫ ((restrict A EtaImages.continuity.2 U.hom).obj F).obj.map (diagObj U).op) he).trans ?_
    change (𝟙 _ ≫ F.obj.map ((siteAdj U.hom).counit.app U).op ≫ 𝟙 _) ≫
      F.obj.map ((post U.hom).map (diagObj U)).op = _
    rw [Category.id_comp, Category.comp_id, ← map_comp, ← op_comp]
    congr 2
    apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
    change pullback.lift _ _ _ ≫ pullback.fst U.hom U.hom = 𝟙 _
    rw [pullback.lift_fst]
    rfl
  rw [← (IsIso.comp_inv_eq _).mpr h.symm]
  infer_instance
def evalBase (U : X.Etale) :
    inclusion A X ⋙ atObject A U ≅ inverseImage A U.hom ⋙ Derived.sections A U.left :=
  NatIso.ofComponents (fun F => letI := evalMap_iso A c s U F; asIso (evalMap A c s U F)) (by
    intro F G t
    have h := congrArg (fun z => z.hom.app (op U)) ((s.adj U.hom).unit.naturality t)
    change t.hom.app (op U) ≫ evalMap A c s U G =
      evalMap A c s U F ≫ ((inverseImage A U.hom).map t).hom.app _
    unfold evalMap
    rw [Category.assoc, ((inverseImage A U.hom).map t).hom.naturality, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun z => z ≫ ((inverseImage A U.hom).obj G).obj.map (diagObj U).op) h)

lemma diag_natural {U' U : X.Etale} (t : U' ⟶ U) :
    diagObj U' ≫ (change U'.hom).map t =
      (overIdentity t.left).inv ≫ (change t.left).map (diagObj U) ≫
      (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
        t.left U.hom U'.hom t.w.symm).inv.app U := by
  apply (Scheme.Etale.forget U'.left ⋙ Over.forget U'.left).map_injective
  change (diagObj U').left ≫ ((change U'.hom).map t).left =
    (overIdentity t.left).inv.left ≫ ((change t.left).map (diagObj U)).left ≫ _
  apply pullback.hom_ext <;> simp [change, diagObj, overIdentity, identityObject]

def resCoeff {U' U : X.Etale} (t : U' ⟶ U) :=
  (inverseComp (c := c) s.adj t.left U.hom U'.hom t.w.symm).inv

lemma resUnit {U' U : X.Etale} (t : U' ⟶ U) (F : Sh X A) :
    (s.adj U.hom).unit.app F ≫
      (direct A c U.hom).map ((s.adj t.left).homEquiv _ _ ((resCoeff A c s t).app F)) =
    (s.adj U'.hom).unit.app F ≫ (directComp A c t.left U.hom U'.hom t.w.symm).inv.app _ := by
  rw [Adjunction.homEquiv_unit, map_comp, ← Category.assoc]
  have h := (unit_conjugateEquiv_symm (s.adj U'.hom) ((s.adj U.hom).comp (s.adj t.left))
    (directComp A c t.left U.hom U'.hom t.w.symm).inv F).symm
  simp only [Adjunction.comp_unit_app, Functor.comp_map] at h
  exact h

lemma eval_restrict {U' U : X.Etale} (t : U' ⟶ U) (F : Sh X A) :
    F.obj.map t.op ≫ evalMap A c s U' F =
    evalMap A c s U F ≫ (Derived.sections A U.left).map
      ((s.adj t.left).homEquiv _ _ ((resCoeff A c s t).app F)) ≫
      (sectionsIso A c t.left).hom.app _ := by
  let b := (s.adj t.left).homEquiv _ _ ((resCoeff A c s t).app F)
  let N := (inverseImage A U'.hom).obj F
  let d := (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
        t.left U.hom U'.hom t.w.symm).inv.app U
  have he : ((s.adj U.hom).unit.app F).hom.app (op U) ≫
      b.hom.app (op ((change U.hom).obj U)) =
      ((s.adj U'.hom).unit.app F).hom.app (op U) ≫ N.obj.map d.op := by
    have e := congrArg (fun z => z.hom.app (op U)) (resUnit A c s t F)
    simp only [directComp, sheafPushforwardContinuousComp', sheafPushforwardContinuousComp,
      Iso.trans_inv, Iso.refl_inv, NatTrans.comp_app, NatTrans.id_app] at e
    erw [Category.comp_id] at e
    exact e
  unfold evalMap
  change _ = (_ ≫ _) ≫ b.hom.app _ ≫ N.obj.map (overIdentity t.left).inv.op
  rw [Category.assoc]
  erw [b.hom.naturality_assoc (diagObj U).op]
  conv_rhs => rw [← Category.assoc, he]
  erw [← Category.assoc, ((s.adj U'.hom).unit.app F).hom.naturality t.op, Category.assoc]
  change _ ≫ N.obj.map ((change U'.hom).map t).op ≫ N.obj.map (diagObj U').op =
    (_ ≫ N.obj.map d.op) ≫ N.obj.map ((change t.left).map (diagObj U)).op ≫ _
  simp only [Category.assoc, ← map_comp, ← op_comp, d]
  erw [diag_natural t]

open Low
abbrev evalFun (U : X.Etale) := inclusion A X ⋙ atObject A U

def evalRes {U' U : X.Etale} (t : U' ⟶ U) : atObject A U ⟶ atObject A U' :=
  (evaluation _ A).map t.op

def transposeRes {U' U : X.Etale} (t : U' ⟶ U) :
    inverseImage A U.hom ⟶ inverseImage A U'.hom ⋙ direct A c t.left where
  app F := (s.adj t.left).homEquiv _ _ ((resCoeff A c s t).app F)
  naturality F G f := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← Category.assoc,
      ← Adjunction.unit_naturality, Category.assoc, Functor.comp_map, Category.assoc,
      ← map_comp]
    erw [← (direct A c t.left).map_comp]
    exact congrArg (fun z => _ ≫ (direct A c t.left).map z) ((resCoeff A c s t).naturality f)

def evalDerived (ex : exactShriek A) (U : X.Etale) :
    singleFunctor _ 0 ⋙ derive (evalFun A U) ≅
      inverseImage A U.hom ⋙ singleFunctor _ 0 ⋙ RGamma A U.left := by
  have hu : Etale U.hom := U.prop
  have := s.add U.hom
  have := (ex U.hom).2.2
  have := (EtaDerived.compIso (evalBase A c s U).symm).1
  let j : singleFunctor _ 0 ⋙ s.pull U.hom ≅ inverseImage A U.hom ⋙ singleFunctor _ 0 :=
    NatIso.ofComponents (pullOne s U.hom) (fun f => EtaLowEdge.oneNat _ (s.law U.hom).1 f)
  exact isoWhiskerLeft _ (asIso (comparison (evalBase A c s U).symm)) ≪≫
    isoWhiskerRight j (RGamma A U.left)
lemma finishRestriction {B D E : Type*} [Category* B] [Category* D] [Category* E]
    {R : D ⥤ E} {H : E ⥤ B} {I : D ⥤ B} (d : I ⟶ R ⋙ H)
    {M M' : B} {X Y : E} {P Q : D} (v : M ⟶ M') (a : M' ⟶ I.obj P) (b : M ⟶ H.obj X)
    (r : X ⟶ R.obj P) (x : X ⟶ Y) (p : P ⟶ Q) (y : Y ⟶ R.obj Q)
    (h : b ≫ H.map r = v ≫ a ≫ d.app P) (hr : r ≫ R.map p = x ≫ y)
    [IsIso (d.app Q)] :
    v ≫ (a ≫ I.map p) = (b ≫ H.map x) ≫ H.map y ≫ inv (d.app Q) := by
  rw [← Category.assoc _ _ (inv _), IsIso.eq_comp_inv, Category.assoc, Category.assoc,
    d.naturality, Functor.comp_map, ← Category.assoc, ← Category.assoc,
    Category.assoc v a, ← h, Category.assoc, ← map_comp, hr, map_comp, Category.assoc]

lemma restrictionDerived (ex : exactShriek A) {U' U : X.Etale} (t : U' ⟶ U) (F : Sh X A)
    (hc : IsIso (comparison (sectionsIso A c t.left))) :
    (whiskerLeft (inclusion A X) (evalRes A t)).rightDerivedFunctorPlus.app (one F) ≫
      (evalDerived A c s ex U').hom.app F =
    (evalDerived A c s ex U).hom.app F ≫
      (RGamma A U.left).map ((s.derivedAdj t.left).homEquiv _ _
        ((pullOne s t.left _).hom ≫ (singleFunctor _ 0).map ((resCoeff A c s t).app F))) ≫
      inv ((comparison (sectionsIso A c t.left)).app (one ((inverseImage A U'.hom).obj F))) := by
  have := s.add t.left
  have := s.add U.hom
  have := s.add U'.hom
  let e := transposeRes A c s t
  let d := sectionsIso A c t.left
  let b := (evalBase A c s U).symm
  let a := (evalBase A c s U').symm
  let v := whiskerLeft (inclusion A X) (evalRes A t)
  have h := derivedRestriction e d b a v (liftRes e) (liftRes_unit e) (by
    intro M
    rw [← Category.assoc (v.app M)]
    exact ((d.app _).eq_comp_inv).mpr (by rw [Category.assoc]; exact (eval_restrict A c s t M).symm)) (one F)
  have hr := singleRes (s.adj t.left) (s.derivedAdj t.left) (s.law t.left)
    (s.law U.hom).1 (s.law U'.hom).1 e F ((resCoeff A c s t).app F) rfl
  change v.rightDerivedFunctorPlus.app (one F) ≫
      ((comparison a).app (one F) ≫ (RGamma A U'.left).map (pullOne s U'.hom F).hom) =
    ((comparison b).app (one F) ≫ (RGamma A U.left).map (pullOne s U.hom F).hom) ≫ _ ≫ _
  exact finishRestriction (comparison d) _ _ _ _ _ _ _ h hr

def evalIso (ex : exactShriek A) (U : X.Etale) (n : ℕ) :
    classes A X n ⋙ atObject A U ≅ inverseImage A U.hom ⋙ H A U.left n :=
  isoWhiskerLeft (singleFunctor _ 0) (postIso (inclusion A X) (atObject A U) n).symm ≪≫
    isoWhiskerRight (evalDerived A c s ex U) (homologyFunctor A n)

lemma restriction (ex : exactShriek A) {U' U : X.Etale} (t : U' ⟶ U) (F : Sh X A)
    (hc : IsIso (comparison (sectionsIso A c t.left))) (n : ℕ) :
    ((classes A X n).obj F).map t.op ≫ (evalIso A c s ex U' n).hom.app F =
      (evalIso A c s ex U n).hom.app F ≫ pullCohomology s t.left hc
        ((resCoeff A c s t).app F) n := by
  let P := postIso (inclusion A X) (atObject A U) n
  let P' := postIso (inclusion A X) (atObject A U') n
  let T := homologyFunctor A n
  change (evalRes A t).app _ ≫ P'.inv.app (one F) ≫ T.map ((evalDerived A c s ex U').hom.app F) =
    (P.inv.app (one F) ≫ T.map ((evalDerived A c s ex U).hom.app F)) ≫ T.map _
  rw [← cancel_epi (P.hom.app (one F)), ← Category.assoc, ← post_natural,
    Category.assoc, P'.hom_inv_id_app_assoc, ← map_comp, restrictionDerived A c s ex t F hc,
    ← Category.assoc (P.hom.app _), P.hom_inv_id_app_assoc, map_comp]
  rfl
end
section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive]

def singleC (B : Type*) [Category* B] [Abelian B] :=
  (CochainComplex.plus B).lift (CochainComplex.singleFunctor B 0) (fun _ => ⟨0, inferInstance⟩)

def singleIso (B : Type*) [Category* B] [Abelian B] :
    singleFunctor B 0 ≅ singleC B ⋙ Q :=
  ((whiskeringRight _ _ _).obj ι).preimageIso
    (singleFunctorιIso B 0 ≪≫ DerivedCategory.singleFunctorIsoCompQ B 0)

def singleExact [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    singleFunctor C 0 ⋙ derive F ≅ F ⋙ singleFunctor D 0 := by
  have := EtaDerived.exactUnit F
  let t : singleC C ⋙ F.mapCochainComplexPlus ≅ F ⋙ singleC D :=
    ((whiskeringRight _ _ _).obj (CochainComplex.Plus.ι D)).preimageIso
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0)
  exact isoWhiskerRight (singleIso C) _ ≪≫
    isoWhiskerLeft (singleC C) (asIso F.rightDerivedFunctorPlusUnit).symm ≪≫
    isoWhiskerRight t Q ≪≫ isoWhiskerLeft F (singleIso D).symm

def exactHomology [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℤ) :
    derive F ⋙ homologyFunctor D n ≅ homologyFunctor C n ⋙ F := by
  have := EtaDerived.exactUnit F
  apply (Localization.fullyFaithfulWhiskeringLeft Q (CochainComplex.Plus.quasiIso C) D).preimageIso
  exact isoWhiskerRight (asIso F.rightDerivedFunctorPlusUnit).symm (homologyFunctor D n) ≪≫
    rawIso (𝟭 C) F n

lemma exactHomology_unit [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) (K : CochainComplex.Plus C) :
    (homologyFunctor D n).map (F.rightDerivedFunctorPlusUnit.app K) ≫
      (exactHomology F n).hom.app (Q.obj K) =
    (DerivedCategory.homologyFunctorFactors D n).hom.app
        (F.mapCochainComplexPlus.obj K).obj ≫
      ((K.obj.sc n).mapHomologyIso F).hom ≫
      F.map ((DerivedCategory.homologyFunctorFactors C n).inv.app K.obj) := by
  have := EtaDerived.exactUnit F
  let e : Q ⋙ (derive F ⋙ homologyFunctor D n) ≅ Q ⋙ (homologyFunctor C n ⋙ F) := isoWhiskerRight (asIso F.rightDerivedFunctorPlusUnit).symm (homologyFunctor D n) ≪≫
    rawIso (𝟭 C) F n
  have h : (exactHomology F n).hom.app (Q.obj K) = e.hom.app K :=
    NatTrans.congr_app ((Localization.fullyFaithfulWhiskeringLeft Q
      (CochainComplex.Plus.quasiIso C) D).map_preimage (X := derive F ⋙ homologyFunctor D n) (Y := homologyFunctor C n ⋙ F) e.hom) K
  rw [h]
  change _ ≫ (homologyFunctor D n).map ((inv F.rightDerivedFunctorPlusUnit).app K) ≫
    (rawIso (𝟭 C) F n).hom.app K = _
  rw [← map_comp_assoc, ← NatTrans.comp_app, IsIso.hom_inv_id, NatTrans.id_app, map_id, Category.id_comp]
  rfl

def higherIso {F F' : C ⥤ D} [F.Additive] [F'.Additive] (e : F ≅ F') (n : ℕ) :
    higher F n ≅ higher F' n :=
  isoWhiskerLeft _ (isoWhiskerRight
    (show derive F ≅ derive F' from
      ⟨e.hom.rightDerivedFunctorPlus, e.inv.rightDerivedFunctorPlus,
        by rw [← NatTrans.rightDerivedFunctorPlus_comp, e.hom_inv_id, NatTrans.rightDerivedFunctorPlus_id],
        by rw [← NatTrans.rightDerivedFunctorPlus_comp, e.inv_hom_id, NatTrans.rightDerivedFunctorPlus_id]⟩) _)

def higherPost (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (n : ℕ) :
    higher (F ⋙ G) n ≅ higher F n ⋙ G :=
  isoWhiskerLeft _ (postIso F G n)

def higherPre [EnoughInjectives D] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesInjectiveObjects] (G : D ⥤ E) [G.Additive] (n : ℕ) :
    higher (F ⋙ G) n ≅ F ⋙ higher G n := by
  have := (EtaDerived.compIso (F := F) (G := G) (Iso.refl (F ⋙ G))).1
  exact isoWhiskerLeft (singleFunctor C 0) (isoWhiskerRight
    (asIso (comparison (F := F) (G := G) (Iso.refl (F ⋙ G)))) (homologyFunctor E n)) ≪≫
    isoWhiskerRight (singleExact F) (derive G ⋙ homologyFunctor E n)
end

section
variable (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
    [HasColimitsOfSize.{u,u} A]
    {X Y : Scheme.{u}}

omit [HasColimitsOfSize.{u,u} A] in
lemma zeroClasses (n : ℕ) (hn : 0 < n) (F : Sh X A) :
    IsZero ((presheafToSheaf X.smallEtaleTopology A).obj ((classes A X n).obj F)) := by
  let G := presheafToSheaf X.smallEtaleTopology A
  have := EtaDerived.additiveLex G
  let t := (higherPost (inclusion A X) G n).symm ≪≫
    higherIso (sheafificationNatIso X.smallEtaleTopology A).symm n ≪≫
    isoWhiskerRight (singleExact (𝟭 (Sh X A))) (homologyFunctor (Sh X A) n)
  exact (isZero_homology_of_isLE ((singleFunctor (Sh X A) 0).obj F) 0 n
    (by omega)).of_iso (t.app F)
end

theorem vanishing : Specs.GeoVolumeTwo.EtaSlice.vanishing.{u} := by
  intro X n hn F U x
  let P := (classes AddCommGrpCat.{u} X n).obj F
  apply Presheaf.equalizerSieve_mem X.smallEtaleTopology (toSheafify X.smallEtaleTopology P)
  have h := (inclusion AddCommGrpCat.{u} X ⋙ atObject _ U).map_isZero (zeroClasses _ n hn F)
  rw [h.eq_zero_of_tgt ((toSheafify X.smallEtaleTopology P).app (op U))]
  rfl

theorem vanishingMod : Specs.GeoVolumeTwo.EtaSlice.vanishingMod.{u} := by
  intro R _ X n hn F U x
  let P := (classes (ModuleCat.{u} R) X n).obj F
  apply Presheaf.equalizerSieve_mem X.smallEtaleTopology (toSheafify X.smallEtaleTopology P)
  have h := (inclusion (ModuleCat.{u} R) X ⋙ atObject _ U).map_isZero (zeroClasses _ n hn F)
  rw [h.eq_zero_of_tgt ((toSheafify X.smallEtaleTopology P).app (op U))]
  rfl
section
variable {W X Y Z : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} [hg : Etale g] [hp : Etale p]
    (h : IsPullback p q f g)
def sliceSite (U : Y.Etale) :
    (post p).obj ((change q).obj U) ≅ (change f).obj ((post g).obj U) :=
  let a := (IsPullback.of_hasPullback U.hom q).paste_vert h.flip
  MorphismProperty.Over.isoMk a.isoPullback a.isoPullback_hom_snd

def siteComp {B C D : Scheme.{u}} (i : B ⟶ C) (j : C ⟶ D) (k : B ⟶ D)
    (w : k = i ≫ j) := MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) i j k w

include h in
lemma siteEq (U : Z.Etale) :
    (post p).map ((siteComp q g _ h.w).inv.app U ≫ (siteComp p f _ rfl).hom.app U) ≫
      (siteAdj p).counit.app ((change f).obj U) =
    (sliceSite h ((change g).obj U)).hom ≫
      (change f).map ((siteAdj g).counit.app U) := by
  apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
  let a := (IsPullback.of_hasPullback (pullback.snd U.hom g) q).paste_vert h.flip
  change ((siteComp q g _ h.w).inv.app U).left ≫ ((siteComp p f _ rfl).hom.app U).left ≫
    pullback.fst (pullback.snd U.hom f) p =
    a.isoPullback.hom ≫ ((change f).map ((siteAdj g).counit.app U)).left
  apply pullback.hom_ext <;> simp [siteComp, siteAdj, change]

include h in
def siteIso : change q ⋙ post p ≅ post g ⋙ change f :=
  NatIso.ofComponents (sliceSite h) (by
    intro U V t
    apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
    change ((change q).map t).left ≫ (sliceSite h V).hom.left =
      (sliceSite h U).hom.left ≫ ((change f).map ((post g).map t)).left
    apply pullback.hom_ext <;> simp [sliceSite, change, post])

variable (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    (c : continuousChange.{u})
include h in
def resIso :
    direct A c f ⋙ restrict A EtaImages.continuity.2 g ≅
    restrict A EtaImages.continuity.2 p ⋙ direct A c q := by
  letI := c f
  letI := c q
  letI := EtaImages.continuity.2 g
  letI := EtaImages.continuity.2 p
  letI := isContinuous_comp (post g) (change f) Y.smallEtaleTopology Z.smallEtaleTopology X.smallEtaleTopology
  letI := isContinuous_comp (change q) (post p) Y.smallEtaleTopology W.smallEtaleTopology X.smallEtaleTopology
  exact sheafPushforwardContinuousIso (siteIso h).symm A Y.smallEtaleTopology X.smallEtaleTopology

include h in
omit [Abelian A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A] in
lemma resEq (F : Sh X A) :
    (direct A c f).map ((resAdj A c p).unit.app F) ≫
      (directComp A c p f _ rfl).hom.app _ ≫ (directComp A c q g _ h.w).inv.app _ =
    (resAdj A c g).unit.app ((direct A c f).obj F) ≫
      (direct A c g).map ((resIso h A c).hom.app F) := by
  ext U
  simp only [directComp, sheafPushforwardContinuousComp', sheafPushforwardContinuousComp,
    Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, NatTrans.comp_app,
    NatTrans.id_app, Category.id_comp]
  erw [Category.comp_id]
  change (𝟙 _ ≫ F.obj.map ((siteAdj p).counit.app ((change f).obj U.unop)).op ≫ 𝟙 _) ≫
    F.obj.map ((post p).map ((siteComp p f _ rfl).hom.app U.unop)).op ≫
    F.obj.map ((post p).map ((siteComp q g _ h.w).inv.app U.unop)).op =
    (𝟙 _ ≫ F.obj.map ((change f).map ((siteAdj g).counit.app U.unop)).op ≫ 𝟙 _) ≫
    F.obj.map (sliceSite h ((change g).obj U.unop)).hom.op
  simp only [Category.id_comp, Category.comp_id, ← map_comp, ← op_comp, siteEq h]

section
variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
  {L L' : B ⥤ C} {R : C ⥤ B} {M M' : D ⥤ E} {S : E ⥤ D}
  {G : B ⥤ D} {J : C ⥤ E}

lemma changeAdj (a : L ⊣ R) (b : M ⊣ S) (a' : L' ⊣ R) (b' : M' ⊣ S)
    (α : R ⋙ G ⟶ J ⋙ S) (e : G ⋙ M' ≅ L' ⋙ J)
    (he : ∀ x, G.map (a'.unit.app x) ≫ α.app _ =
      b'.unit.app _ ≫ S.map (e.hom.app x)) :
    IsIso ((mateEquiv a b).symm α) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro x
  let i := (a.leftAdjointUniq a').app x
  let j := (b.leftAdjointUniq b').app (G.obj x)
  have hi : a.unit.app x ≫ R.map i.hom = a'.unit.app x :=
    NatTrans.congr_app (a.unit_leftAdjointUniq_hom a') x
  have hj : b.unit.app _ ≫ S.map j.hom = b'.unit.app _ :=
    NatTrans.congr_app (b.unit_leftAdjointUniq_hom b') _
  have hx : G.map (a.unit.app x) ≫ α.app (L.obj x) = b.unit.app (G.obj x) ≫ S.map (((mateEquiv a b).symm α).app x) := unit_mateEquiv_symm a b α x
  have eq : ((mateEquiv a b).symm α).app x ≫ J.map i.hom = j.hom ≫ e.hom.app x := by
    apply (b.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, map_comp, map_comp,
      ← Category.assoc, ← Category.assoc, ← hx, hj, ← he, ← hi,
      map_comp, Category.assoc, Category.assoc, ← comp_map J S, ← α.naturality]
    rfl
  rw [← (IsIso.comp_inv_eq (J.map i.hom)).mpr eq.symm]
  infer_instance

lemma transfer_eq (a : L ⊣ R) (b : M ⊣ S) (α : R ⋙ G ⟶ J ⋙ S)
    {x : B} {y : D} {z : B} {l : C} {t v : D} {k : E}
    (i : l ⟶ L.obj x) (j : y ⟶ G.obj x) (d : M.obj y ⟶ k) (r : k ⟶ J.obj l)
    (u : x ⟶ z) (w : z ⟶ R.obj l) (m : t ⟶ G.obj z) (n : v ⟶ S.obj k)
    (u' : y ⟶ t) (w' : t ⟶ v)
    (hu : u ≫ w ≫ R.map i = a.unit.app x)
    (hm : j ≫ G.map u = u' ≫ m)
    (ha : m ≫ G.map w ≫ α.app l = w' ≫ n ≫ S.map r)
    (hd : u' ≫ w' ≫ n = b.unit.app y ≫ S.map d) :
    M.map j ≫ ((mateEquiv a b).symm α).app x = d ≫ r ≫ J.map i := by
  have hx : G.map (a.unit.app x) ≫ α.app (L.obj x) = b.unit.app (G.obj x) ≫ S.map (((mateEquiv a b).symm α).app x) := unit_mateEquiv_symm a b α x
  apply (b.homEquiv _ _).injective
  rw [b.homEquiv_naturality_left, Adjunction.homEquiv_unit, ← hx,
      ← hu, map_comp, map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc j, hm, Category.assoc, ← comp_map R G, α.naturality, Functor.comp_map,
      reassoc_of% ha, Adjunction.homEquiv_unit, map_comp, map_comp]
  rw [reassoc_of% hd]

lemma transfer (a : L ⊣ R) (b : M ⊣ S) (α : R ⋙ G ⟶ J ⋙ S)
    {x : B} {y : D} {z : B} {l : C} {t v : D} {k : E}
    (i : l ⟶ L.obj x) (j : y ⟶ G.obj x) (d : M.obj y ⟶ k) (r : k ⟶ J.obj l)
    [IsIso i] [IsIso j] [IsIso d] [IsIso r]
    (u : x ⟶ z) (w : z ⟶ R.obj l) (m : t ⟶ G.obj z) (n : v ⟶ S.obj k)
    (u' : y ⟶ t) (w' : t ⟶ v)
    (hu : u ≫ w ≫ R.map i = a.unit.app x)
    (hm : j ≫ G.map u = u' ≫ m)
    (ha : m ≫ G.map w ≫ α.app l = w' ≫ n ≫ S.map r)
    (hd : u' ≫ w' ≫ n = b.unit.app y ≫ S.map d) :
    IsIso (((mateEquiv a b).symm α).app x) := by
  have eq := transfer_eq a b α i j d r u w m n u' w' hu hm ha hd
  rw [← (IsIso.inv_comp_eq (M.map j)).mpr eq.symm]
  infer_instance
end

variable [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
    (s : Derived.System A c)

include h in
lemma ordinary : IsIso (Etale.baseChange (A := A) (c := c) s.adj h.w) := by
  apply changeAdj (s.adj p) (s.adj g) (resAdj A c p) (resAdj A c g) _ (resIso h A c)
  exact resEq h A c

section
variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    [Abelian B] [Abelian C] [Abelian D] [Abelian E]
    [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
    {R : C ⥤ B} {S : E ⥤ D} {G : B ⥤ D} {J : C ⥤ E} {T : C ⥤ D}
    [R.Additive] [S.Additive] [G.Additive] [J.Additive] [T.Additive]
    [EnoughInjectives E]
omit [EnoughInjectives D] in
lemma squareLaw (e : R ⋙ G ≅ T) (e' : J ⋙ S ≅ T)
    [IsIso (comparison e)] (K : CochainComplex.Plus C) :
    G.rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj K) ≫
      (derive G).map (R.rightDerivedFunctorPlusUnit.app K) ≫
      (inv (comparison e) ≫ comparison e').app (Q.obj K) =
    Q.map ((e.hom ≫ e'.inv).mapCochainComplexPlus.app K) ≫
      S.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) ≫
      (derive S).map (J.rightDerivedFunctorPlusUnit.app K) := by
  have h₁ := EtaDerived.comparison_app e K
  have h₂ := EtaDerived.comparison_app e' K
  rw [NatTrans.comp_app, NatTrans.mapCochainComplexPlus_comp, NatTrans.comp_app, map_comp,
    Category.assoc, ← h₂]
  have hj : e.hom.mapCochainComplexPlus.app K ≫ e.inv.mapCochainComplexPlus.app K = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp, e.hom_inv_id,
      NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]
  have hr : Q.map (e.hom.mapCochainComplexPlus.app K) ≫ T.rightDerivedFunctorPlusUnit.app K =
      (G.rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj K) ≫
        (derive G).map (R.rightDerivedFunctorPlusUnit.app K)) ≫
        (inv (comparison e)).app (Q.obj K) := by
    rw [← cancel_mono ((comparison e).app (Q.obj K)), Category.assoc, h₁,
      ← Category.assoc (Q.map _), ← Q.map_comp, hj, map_id, Category.id_comp,
      Category.assoc _ ((CategoryTheory.inv (comparison e)).app _)]
    simp
  erw [← Category.assoc (Q.map _), hr]
  simp only [Category.assoc]
end
section
variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    [Abelian B] [Abelian C] [Abelian D] [Abelian E]
    [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
    {L : B ⥤ C} {M : D ⥤ E} {R : C ⥤ B} {S : E ⥤ D}
    {G : B ⥤ D} {J : C ⥤ E}
    [L.Additive] [M.Additive] [R.Additive] [S.Additive] [G.Additive] [J.Additive]
    (a : L ⊣ R) (b : M ⊣ S) (a' : derive L ⊣ derive R) (b' : derive M ⊣ derive S)
    (ha : compatible a a') (hb : compatible b b')
    (α : R ⋙ G ⟶ J ⋙ S) (α' : derive R ⋙ derive G ⟶ derive J ⋙ derive S)

include hb in
omit [EnoughInjectives B] [EnoughInjectives C] in
lemma unitSquare (K : CochainComplex.Plus B) :
    let V := G.mapCochainComplexPlus.obj K
    let β := (mateEquiv a b).symm α
    letI := hb.1
    Q.map (G.mapCochainComplexPlus.map (a.unit.mapCochainComplexPlus.app K)) ≫
      Q.map (α.mapCochainComplexPlus.app (L.mapCochainComplexPlus.obj K)) ≫
      S.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj (L.mapCochainComplexPlus.obj K)) =
    b'.unit.app (Q.obj V) ≫ (derive S).map
      (CategoryTheory.inv (M.rightDerivedFunctorPlusUnit.app V) ≫ Q.map (β.mapCochainComplexPlus.app K)) := by
  intro V β
  have := hb.1
  have eq : G.mapCochainComplexPlus.map (a.unit.mapCochainComplexPlus.app K) ≫
      α.mapCochainComplexPlus.app (L.mapCochainComplexPlus.obj K) =
    b.unit.mapCochainComplexPlus.app V ≫ S.mapCochainComplexPlus.map (β.mapCochainComplexPlus.app K) := by
    ext i
    exact unit_mateEquiv_symm a b α (K.obj.X i)
  rw [← Category.assoc, ← Q.map_comp, eq, Q.map_comp, Category.assoc, ← unitLaw b b' hb V]
  have hn := S.rightDerivedFunctorPlusUnit.naturality (β.mapCochainComplexPlus.app K)
  erw [hn]
  simp only [Category.assoc, ← map_comp, IsIso.hom_inv_id_assoc]
  rfl

include ha hb in
lemma derivedMate_unit
    (hs : ∀ K : CochainComplex.Plus C,
      G.rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj K) ≫
      (derive G).map (R.rightDerivedFunctorPlusUnit.app K) ≫ α'.app (Q.obj K) =
      Q.map (α.mapCochainComplexPlus.app K) ≫
        S.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) ≫
        (derive S).map (J.rightDerivedFunctorPlusUnit.app K)) :
    ∀ K : CochainComplex.Plus B,
    letI := hb.1
    let V := G.mapCochainComplexPlus.obj K
    let U := L.mapCochainComplexPlus.obj K
    (derive M).map (G.rightDerivedFunctorPlusUnit.app K) ≫
      ((mateEquiv a' b').symm α').app (Q.obj K) =
    (CategoryTheory.inv (M.rightDerivedFunctorPlusUnit.app V) ≫
      Q.map (((mateEquiv a b).symm α).mapCochainComplexPlus.app K)) ≫
      J.rightDerivedFunctorPlusUnit.app U ≫ (derive J).map (L.rightDerivedFunctorPlusUnit.app K) := by
  intro K
  have := hb.1
  let V := G.mapCochainComplexPlus.obj K
  let U := L.mapCochainComplexPlus.obj K
  let β := (mateEquiv a b).symm α
  exact transfer_eq a' b' α' (L.rightDerivedFunctorPlusUnit.app K)
    (G.rightDerivedFunctorPlusUnit.app K)
    (CategoryTheory.inv (M.rightDerivedFunctorPlusUnit.app V) ≫ Q.map (β.mapCochainComplexPlus.app K))
    (J.rightDerivedFunctorPlusUnit.app U)
    (Q.map (a.unit.mapCochainComplexPlus.app K))
    (R.rightDerivedFunctorPlusUnit.app U)
    (G.rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj U))
    (S.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj U))
    (Q.map (G.mapCochainComplexPlus.map (a.unit.mapCochainComplexPlus.app K)))
    (Q.map (α.mapCochainComplexPlus.app U))
    (unitLaw a a' ha K) (G.rightDerivedFunctorPlusUnit.naturality _).symm
    (hs U) (unitSquare a b b' hb α K)

include ha hb in
lemma derivedMate [L.PreservesInjectiveObjects]
    (hβ : IsIso ((mateEquiv a b).symm α))
    (hs : ∀ K : CochainComplex.Plus C,
      G.rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj K) ≫
      (derive G).map (R.rightDerivedFunctorPlusUnit.app K) ≫ α'.app (Q.obj K) =
      Q.map (α.mapCochainComplexPlus.app K) ≫
        S.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) ≫
        (derive S).map (J.rightDerivedFunctorPlusUnit.app K)) :
    IsIso ((mateEquiv a' b').symm α') := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  obtain ⟨n, hn⟩ := X.property
  have := (X.isGE_ι_obj_iff n).mp hn
  obtain ⟨T, _, ⟨e⟩⟩ := exists_injective_nonempty_iso X n
  rw [← NatTrans.isIso_app_iff_of_iso _ e]
  let K := (InjectiveObject.ι B).mapCochainComplexPlus.obj T
  let V := G.mapCochainComplexPlus.obj K
  let U := L.mapCochainComplexPlus.obj K
  let β := (mateEquiv a b).symm α
  have := hb.1
  have := ha.1
  have (i : ℤ) : Injective (U.obj.X i) := L.injective_obj_of_injective (T.obj.X i).property
  have := EtaDerived.unitIso J U
  have hβK : IsIso (β.mapCochainComplexPlus.app K) := by
    have : IsIso β := hβ
    refine ⟨(CategoryTheory.inv β).mapCochainComplexPlus.app K, ?_, ?_⟩ <;>
      rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp] <;>
      simp only [IsIso.hom_inv_id, IsIso.inv_hom_id, NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]
  have eq := derivedMate_unit a b a' b' ha hb α α' hs K
  rw [← (IsIso.inv_comp_eq _).mpr eq.symm]
  infer_instance
end

omit hp in
include h in
lemma derivedSquare (ex : exactShriek A) : IsIso (s.bc h.w) := by
  have : Etale p := by rw [← h.isoPullback_hom_fst]; infer_instance
  have := (ex p).2.2
  have := s.add p
  have := s.add g
  have := s.compIso p f _ rfl
  exact derivedMate (s.adj p) (s.adj g) (s.derivedAdj p) (s.derivedAdj g)
    (s.law p) (s.law g)
    ((directComp A c p f _ rfl).hom ≫ (directComp A c q g _ h.w).inv)
    ((s.comp p f _ rfl).hom ≫ (s.comp q g _ h.w).inv)
    (ordinary h A c s)
    (squareLaw (directComp A c p f _ rfl) (directComp A c q g _ h.w))

/-- On cohomology sheaves this is the map induced by the derived mate itself. -/
def higherSquare (a : imageLaws A) (ex : exactShriek A) (n : ℕ) :
    Rq (A := A) c f n ⋙ inverseImage A g ≅
    inverseImage A p ⋙ Rq (A := A) c q n := by
  have := s.add p
  have := s.add g
  have := s.exactLeft p
  have := s.exactLeft g
  have := (a.2.1 p).2.1
  have := (a.2.1 g).2.1
  have := derivedSquare h A c s ex
  exact isoWhiskerLeft (singleFunctor (Sh X A) 0 ⋙ push A c f)
    (exactHomology (inverseImage A g) n).symm ≪≫
    isoWhiskerLeft (singleFunctor (Sh X A) 0)
      (isoWhiskerRight (asIso (s.bc h.w)) (homologyFunctor (Sh Y A) n)) ≪≫
    isoWhiskerRight (singleExact (inverseImage A p)) (push A c q ⋙ homologyFunctor _ n)

include s in
lemma globalComp {B C : Scheme.{u}} (i : B ⟶ C) :
    IsIso (comparison (sectionsIso A c i)) := by
  have := s.inj i
  exact (EtaDerived.compIso (sectionsIso A c i)).1

def pullIso {B C : Scheme.{u}} (i : B ⟶ C) (n : ℕ) :
    s.pull i ⋙ homologyFunctor (Sh B A) n ≅ homologyFunctor (Sh C A) n ⋙ inverseImage A i := by
  have := s.add i
  have := s.exactLeft i
  have := (s.adj i).isLeftAdjoint
  exact exactHomology (inverseImage A i) n

end
section
section
open Low
variable {C D E : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D] [Category.{u+1} E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
  {F : C ⥤ D} {G : D ⥤ E} [F.Additive] [G.Additive]
omit [EnoughInjectives E] in
lemma singleComp (hF : IsIso F.rightDerivedFunctorPlusUnit)
    (hG : IsIso G.rightDerivedFunctorPlusUnit) (hFG : IsIso (F ⋙ G).rightDerivedFunctorPlusUnit)
    (X : C) :
    (comparison (F := F) (G := G) (Iso.refl _)).app (one X) ≫
      (derive G).map (onSingle F hF X).hom ≫ (onSingle G hG (F.obj X)).hom =
    (onSingle (F ⋙ G) hFG X).hom := by
  let K := stalkComplex X
  have hm : (singleMove (F ⋙ G) X).hom =
      G.mapCochainComplexPlus.map (singleMove F X).hom ≫ (singleMove G (F.obj X)).hom := by
    apply (CochainComplex.plus E).ι.map_injective
    change (HomologicalComplex.singleMapHomologicalComplex (F ⋙ G) (.up ℤ) 0).hom.app X = _
    rw [HomologicalComplex.singleMapHomologicalComplex_comp_hom_app]
    erw [Category.id_comp]
    rfl
  rw [← cancel_epi ((F ⋙ G).rightDerivedFunctorPlusUnit.app K)]
  change _ ≫ (comparison (F := F) (G := G) (Iso.refl _)).app (Q.obj K) ≫
    (derive G).map (inv (F.rightDerivedFunctorPlusUnit.app K) ≫ Q.map (singleMove F X).hom) ≫
      inv (G.rightDerivedFunctorPlusUnit.app (stalkComplex (F.obj X))) ≫
      Q.map (singleMove G (F.obj X)).hom = _ ≫
      inv ((F ⋙ G).rightDerivedFunctorPlusUnit.app K) ≫ Q.map (singleMove (F ⋙ G) X).hom
  rw [EtaDerived.comparison_app_assoc, IsIso.hom_inv_id_assoc, hm, Q.map_comp]
  simp only [Iso.refl_inv, NatTrans.mapCochainComplexPlus_id, NatTrans.id_app, map_id,
    Category.id_comp, ← map_comp_assoc, IsIso.hom_inv_id_assoc]
  erw [← G.rightDerivedFunctorPlusUnit.naturality_assoc (singleMove F X).hom,
    IsIso.hom_inv_id_assoc]
  rfl

variable {B : Type*} [Category* B] [Abelian B] {H : E ⥤ B} {I : D ⥤ B}
    [H.Additive] [I.Additive]

def preSingle (F : C ⥤ D) [F.Additive] (I : D ⥤ B) [I.Additive]
    (hF : IsIso F.rightDerivedFunctorPlusUnit) (X : C) :
    (derive (F ⋙ I)).obj (one X) ⟶ (derive I).obj (one (F.obj X)) :=
  (comparison (F := F) (G := I) (Iso.refl _)).app (one X) ≫
    (derive I).map (onSingle F hF X).hom

lemma preSingle_comp (hF : IsIso F.rightDerivedFunctorPlusUnit)
    (hG : IsIso G.rightDerivedFunctorPlusUnit) (hFG : IsIso (F ⋙ G).rightDerivedFunctorPlusUnit)
    (d : G ⋙ H ≅ I) (X : C) :
    preSingle F I hF X ≫ (comparison d).app (one (F.obj X)) ≫
      (derive H).map (onSingle G hG (F.obj X)).hom =
    (comparison (F := F ⋙ G) (G := H) (H := F ⋙ I) (isoWhiskerLeft F d)).app (one X) ≫
      (derive H).map (onSingle (F ⋙ G) hFG X).hom := by
  have h := EtaDerived.comparison_assoc (F := F) (G := G) (J := F ⋙ G)
    (Iso.refl _) d (isoWhiskerLeft F d) (Iso.refl _) (by
      intro x
      simp only [Iso.refl_inv, NatTrans.id_app, map_id, Category.id_comp]
      erw [Category.comp_id]
      rfl) (one X)
  unfold preSingle
  rw [Category.assoc, (comparison d).naturality_assoc, Functor.comp_map, ← Category.assoc,
    ← h, Category.assoc, ← map_comp, ← map_comp, singleComp hF hG hFG X]
end
variable (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
    [HasColimitsOfSize.{u,u} A]
    {X Y : Scheme.{u}}
variable (c : continuousChange.{u}) (s : Derived.System A c)
variable {W Z : Scheme.{u}} {p : W ⟶ X} {U : X.Etale} {U' : W.Etale} {r : U'.left ⟶ U.left}
    (w : r ≫ U.hom = U'.hom ≫ p)

def liftObj : U' ⟶ (change p).obj U :=
  MorphismProperty.Over.homMk (pullback.lift r U'.hom w) (pullback.lift_snd _ _ _)

include w in
lemma diag_over :
    diagObj U' ≫ (change U'.hom).map (liftObj w) =
      (overIdentity r).inv ≫ (change r).map (diagObj U) ≫
      (siteComp r U.hom _ rfl).inv.app U ≫ (siteComp U'.hom p _ w).hom.app U := by
  apply (Scheme.Etale.forget U'.left ⋙ Over.forget U'.left).map_injective
  change (diagObj U').left ≫ ((change U'.hom).map (liftObj w)).left =
    (overIdentity r).inv.left ≫ ((change r).map (diagObj U)).left ≫
      ((siteComp r U.hom _ rfl).inv.app U).left ≫ ((siteComp U'.hom p _ w).hom.app U).left
  apply pullback.hom_ext
  · apply pullback.hom_ext <;> simp [siteComp, change, diagObj, overIdentity, identityObject, liftObj]
  · simp [siteComp, change, diagObj, overIdentity, identityObject]

def overCoeff :=
  (inverseComp (c := c) s.adj r U.hom _ rfl).inv ≫
    (inverseComp (c := c) s.adj U'.hom p _ w).hom

lemma overUnit (F : Sh X A) :
    (s.adj U.hom).unit.app F ≫
      (direct A c U.hom).map ((s.adj r).homEquiv _ _ ((overCoeff A c s w).app F)) =
    (s.adj p).unit.app F ≫ (direct A c p).map ((s.adj U'.hom).unit.app _) ≫
      (directComp A c U'.hom p _ w).hom.app _ ≫ (directComp A c r U.hom _ rfl).inv.app _ := by
  let b := (inverseComp (c := c) s.adj U'.hom p _ w).hom
  let a := (inverseComp (c := c) s.adj r U.hom _ rfl).inv
  let d := directComp A c r U.hom _ rfl
  let e := directComp A c U'.hom p _ w
  let j := (s.adj U.hom).comp (s.adj r)
  let k := (s.adj p).comp (s.adj U'.hom)
  let i := s.adj (r ≫ U.hom)
  have h₁ : i.unit.app F ≫ d.inv.app _ = j.unit.app F ≫
      (direct A c r ⋙ direct A c U.hom).map (a.app F) :=
    unit_conjugateEquiv_symm i j d.inv F
  have h₂ : k.unit.app F ≫ e.hom.app _ = i.unit.app F ≫
      (direct A c (r ≫ U.hom)).map (b.app F) :=
    unit_conjugateEquiv_symm k i e.hom F
  have h : j.unit.app F ≫ (direct A c r ⋙ direct A c U.hom).map (a.app F ≫ b.app F) =
      k.unit.app F ≫ e.hom.app _ ≫ d.inv.app _ := by
    rw [map_comp, ← Category.assoc, ← h₁, Category.assoc, ← d.inv.naturality,
      ← Category.assoc, ← h₂, Category.assoc]
  simp only [j, k, Adjunction.comp_unit_app, Functor.comp_map, Category.assoc] at h
  rw [Adjunction.homEquiv_unit, map_comp]
  exact h

/-- For an object over a different base, the two inverse-image composition maps account for both factorizations of the structure map. -/
lemma eval_over (F : Sh X A) :
    ((s.adj p).unit.app F).hom.app (op U) ≫
      ((inverseImage A p).obj F).obj.map (liftObj w).op ≫
      evalMap A c s U' ((inverseImage A p).obj F) =
    evalMap A c s U F ≫ (Derived.sections A U.left).map
      ((s.adj r).homEquiv _ _ ((overCoeff A c s w).app F)) ≫
      (sectionsIso A c r).hom.app _ := by
  let b := (s.adj r).homEquiv _ _ ((overCoeff A c s w).app F)
  let M := (inverseImage A p).obj F
  let N := (inverseImage A U'.hom).obj M
  let d := (siteComp r U.hom _ rfl).inv.app U
  let e := (siteComp U'.hom p _ w).hom.app U
  have he : ((s.adj U.hom).unit.app F).hom.app (op U) ≫
      b.hom.app (op ((change U.hom).obj U)) =
      ((s.adj p).unit.app F).hom.app (op U) ≫
        ((s.adj U'.hom).unit.app M).hom.app (op ((change p).obj U)) ≫
        N.obj.map e.op ≫ N.obj.map d.op := by
    have h := congrArg (fun z => z.hom.app (op U)) (overUnit A c s w F)
    simp only [directComp, sheafPushforwardContinuousComp', sheafPushforwardContinuousComp,
      Iso.trans_inv, Iso.refl_inv, Iso.trans_hom, Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app] at h
    erw [Category.comp_id, Category.id_comp] at h
    exact h
  unfold evalMap
  change _ = (_ ≫ _) ≫ b.hom.app _ ≫ N.obj.map (overIdentity r).inv.op
  rw [Category.assoc]
  erw [b.hom.naturality_assoc (diagObj U).op]
  conv_rhs => rw [← Category.assoc, he]
  erw [((s.adj U'.hom).unit.app M).hom.naturality_assoc (liftObj w).op]
  change _ ≫ _ ≫ N.obj.map ((change U'.hom).map (liftObj w)).op ≫ N.obj.map (diagObj U').op =
    (_ ≫ _ ≫ N.obj.map e.op ≫ N.obj.map d.op) ≫ N.obj.map ((change r).map (diagObj U)).op ≫ _
  simp only [Category.assoc, ← map_comp, ← op_comp, e, d]
  erw [diag_over w]

variable {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : p ≫ f = q ≫ g)

lemma liftObj_square (V : Z.Etale) :
    liftObj (mapOverObject_w h V) =
      (siteComp q g _ h).inv.app V ≫ (siteComp p f _ rfl).hom.app V := by
  apply (Scheme.Etale.forget W ⋙ Over.forget W).map_injective
  change (liftObj (mapOverObject_w h V)).left =
    ((siteComp q g _ h).inv.app V).left ≫ ((siteComp p f _ rfl).hom.app V).left
  apply pullback.hom_ext
  · apply pullback.hom_ext <;> simp [liftObj, mapOverObject, siteComp, change]
  · simp [liftObj, siteComp, change]

lemma ordinary_over (V : Z.Etale) (F : Sh X A) :
    ((s.adj g).homEquiv _ _ ((Etale.baseChange (c := c) s.adj h).app F)).hom.app (op V) =
      ((s.adj p).unit.app F).hom.app (op ((change f).obj V)) ≫
        ((inverseImage A p).obj F).obj.map (liftObj (mapOverObject_w h V)).op := by
  unfold Etale.baseChange
  rw [Adjunction.homEquiv_unit]
  erw [← unit_mateEquiv_symm (s.adj p) (s.adj g) ((directComp A c p f _ rfl).hom ≫ (directComp A c q g _ h).inv) F]
  simp only [directComp, sheafPushforwardContinuousComp', sheafPushforwardContinuousComp,
      Iso.trans_inv, Iso.refl_inv, Iso.trans_hom, Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app]
  erw [Category.comp_id, Category.id_comp]
  rw [liftObj_square, op_comp, map_comp]
  rfl

open Low
def transposeOver :
    inverseImage A U.hom ⟶ (inverseImage A p ⋙ inverseImage A U'.hom) ⋙ direct A c r where
  app F := (s.adj r).homEquiv _ _ ((overCoeff A c s w).app F)
  naturality F G f := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← Category.assoc,
      ← Adjunction.unit_naturality, Category.assoc, Functor.comp_map, Category.assoc,
      ← map_comp]
    erw [← (direct A c r).map_comp]
    exact congrArg (fun z => _ ≫ (direct A c r).map z) ((overCoeff A c s w).naturality f)

lemma overDerived (ex : exactShriek A) (F : Sh X A)
    (v : evalFun A U ⟶ inverseImage A p ⋙ evalFun A U')
    (hv : ∀ M, v.app M = ((s.adj p).unit.app M).hom.app (op U) ≫
      ((inverseImage A p).obj M).obj.map (liftObj w).op)
    (hc : IsIso (comparison (sectionsIso A c r))) :
    letI := s.add p
    let N := (inverseImage A p).obj F
    v.rightDerivedFunctorPlus.app (one F) ≫
      preSingle (inverseImage A p) (evalFun A U') (s.law p).1 F ≫
      (evalDerived A c s ex U').hom.app N =
    (evalDerived A c s ex U).hom.app F ≫
      (RGamma A U.left).map ((s.derivedAdj r).homEquiv _ _
        ((pullOne s r _).hom ≫ (singleFunctor _ 0).map ((overCoeff A c s w).app F))) ≫
      inv ((comparison (sectionsIso A c r)).app (one ((inverseImage A U'.hom).obj N))) := by
  intro N
  have := s.add p
  have := s.add r
  have := s.add U.hom
  have := s.add U'.hom
  let P := inverseImage A p
  let J := inverseImage A U'.hom
  have := s.exactLeft p
  have := s.exactLeft U'.hom
  have := (s.adj p).isLeftAdjoint
  have := (s.adj U'.hom).isLeftAdjoint
  have hu := EtaDerived.exactUnit (P ⋙ J)
  let e := transposeOver A c s w
  let d := sectionsIso A c r
  let b := (evalBase A c s U).symm
  let a := (evalBase A c s U').symm
  have h := derivedRestriction e d b (isoWhiskerLeft P a) v (liftRes e) (liftRes_unit e) (by
    intro M
    rw [← Category.assoc (v.app M)]
    apply ((d.app _).eq_comp_inv).mpr
    rw [Category.assoc, hv, Category.assoc]
    exact (eval_over A c s w M).symm) (one F)
  have hr := singleRes (s.adj r) (s.derivedAdj r) (s.law r)
    (s.law U.hom).1 hu e F ((overCoeff A c s w).app F) rfl
  change _ ≫ preSingle P (evalFun A U') _ F ≫
      (comparison a).app (one N) ≫ (RGamma A U'.left).map (pullOne s U'.hom N).hom =
    ((comparison b).app (one F) ≫ (RGamma A U.left).map (pullOne s U.hom F).hom) ≫ _ ≫ _
  erw [preSingle_comp (s.law p).1 (s.law U'.hom).1 hu a F]
  exact finishRestriction (comparison d) _ _ _ _ _ _ _ h hr


variable {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : p ≫ f = q ≫ g)

def baseSections (V : Z.Etale) :
    evalFun A ((change f).obj V) ⟶
      inverseImage A p ⋙ evalFun A ((change q).obj ((change g).obj V)) :=
  whiskerRight (whiskerLeft (direct A c f) (s.adj g).unit ≫
    whiskerRight (Etale.baseChange (c := c) s.adj h) (direct A c g)) (evalFun A V)

/-- The map on classes before sheafification. Its cohomological interpretation is proved in classMap_eq. -/
def classMap (V : Z.Etale) (F : Sh X A) (n : ℕ) :
    ((classes A X n).obj F).obj (op ((change f).obj V)) ⟶
      ((classes A W n).obj ((inverseImage A p).obj F)).obj (op ((change q).obj ((change g).obj V))) :=
  letI := s.add p
  (postIso (inclusion A X) (atObject A ((change f).obj V)) n).inv.app (one F) ≫
    (homologyFunctor A n).map ((baseSections A c s h V).rightDerivedFunctorPlus.app (one F) ≫
      preSingle (inverseImage A p) (evalFun A ((change q).obj ((change g).obj V))) (s.law p).1 F) ≫
    (postIso (inclusion A W) (atObject A ((change q).obj ((change g).obj V))) n).hom.app
      (one ((inverseImage A p).obj F))

lemma classMap_eq (ex : exactShriek A) (V : Z.Etale) (F : Sh X A) (n : ℕ) :
    let U := (change f).obj V
    let U' := (change q).obj ((change g).obj V)
    let F' := (inverseImage A p).obj F
    let r := mapOverObject h V
    classMap A c s h V F n =
      (evalIso A c s ex U n).hom.app F ≫
        pullCohomology s r (globalComp A c s r) ((overCoeff A c s (mapOverObject_w h V)).app F) n ≫
        (evalIso A c s ex U' n).inv.app F' := by
  intro U U' F' r
  have := s.add p
  let P := postIso (inclusion A X) (atObject A U) n
  let P' := postIso (inclusion A W) (atObject A U') n
  let T := homologyFunctor A n
  have hv : ∀ M, (baseSections A c s h V).app M =
      ((s.adj p).unit.app M).hom.app (op U) ≫ ((inverseImage A p).obj M).obj.map
        (liftObj (mapOverObject_w h V)).op := by
    intro M
    have he := ordinary_over A c s h V M
    rw [Adjunction.homEquiv_unit] at he
    exact he
  have hd := overDerived A c s (mapOverObject_w h V) ex F (baseSections A c s h V) hv
    (globalComp A c s r)
  rw [← Category.assoc _ _ ((evalIso A c s ex U' n).inv.app F'), ← Iso.app_inv,
    Iso.eq_comp_inv]
  change (P.inv.app (one F) ≫ T.map ((baseSections A c s h V).rightDerivedFunctorPlus.app
      (one F) ≫ preSingle (inverseImage A p) (evalFun A U') (s.law p).1 F) ≫
      P'.hom.app (one F')) ≫ P'.inv.app (one F') ≫ T.map ((evalDerived A c s ex U').hom.app F') =
    (P.inv.app (one F) ≫ T.map ((evalDerived A c s ex U).hom.app F)) ≫ T.map _
  rw [Category.assoc, Category.assoc, P'.hom_inv_id_app_assoc, ← map_comp, Category.assoc,
    hd, map_comp, Category.assoc]
  rfl

end

section
variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    [Abelian B] [Abelian C] [Abelian D] [Abelian E]
    (P : C ⥤ D) (R : D ⥤ E) [P.Additive] [R.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]

lemma homology_comp (S : ShortComplex C) :
    (S.mapHomologyIso (P ⋙ R)).hom =
      ((S.map P).mapHomologyIso R).hom ≫ R.map (S.mapHomologyIso P).hom := by
  rw [(S.homologyData.left.map P).mapHomologyIso_eq R]
  simp only [Iso.trans_hom, mapIso_hom, Iso.symm_hom, Category.assoc, ← R.map_comp]
  change _ = _ ≫ R.map ((S.mapHomologyIso P).inv ≫ (S.mapHomologyIso P).hom)
  rw [Iso.inv_hom_id, map_id, Category.comp_id]
  let h := S.homologyData.left.map (P ⋙ R)
  let k := (S.homologyData.left.map P).map R
  change h.homologyIso.hom = k.homologyIso.hom
  have e : h.cyclesIso.hom = k.cyclesIso.hom := by
    rw [← cancel_mono h.i, h.cyclesIso_hom_comp_i]
    exact k.cyclesIso_hom_comp_i.symm
  rw [← cancel_epi (S.map (P ⋙ R)).homologyπ, h.homologyπ_comp_homologyIso_hom]
  exact (congrArg (fun z => z ≫ h.π) e).trans k.homologyπ_comp_homologyIso_hom.symm

lemma raw_comp [EnoughInjectives B] (F : B ⥤ C) [F.Additive] (i : ℤ) (K : CochainComplex.Plus B) :
    (rawIso F (P ⋙ R) i).hom.app K =
      (rawIso (F ⋙ P) R i).hom.app K ≫ R.map ((rawIso F P i).hom.app K) := by
  let M := (F.mapCochainComplexPlus.obj K).obj
  let N := (P.mapHomologicalComplex _).obj M
  let d := DerivedCategory.homologyFunctorFactors D i
  change _ = (_ ≫ _ ≫ R.map (d.inv.app N)) ≫
    R.map (d.hom.app N ≫ ((M.sc i).mapHomologyIso P).hom ≫ _)
  rw [Category.assoc, Category.assoc, ← map_comp, Iso.inv_hom_id_app_assoc, map_comp]
  simp only [rawIso, Iso.trans_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom,
    whiskerLeft_app, whiskerRight_app, Iso.symm_hom, NatTrans.comp_app]
  change _ ≫ ((M.sc i).mapHomologyIso (P ⋙ R)).hom ≫ _ = _
  rw [homology_comp P R (M.sc i), Category.assoc]
  rfl

lemma post_comp [EnoughInjectives B] (F : B ⥤ C) [F.Additive] (i : ℤ) (X : DerivedCategory.Plus B) :
    (postIso F (P ⋙ R) i).hom.app X =
      (postIso (F ⋙ P) R i).hom.app X ≫ R.map ((postIso F P i).hom.app X) := by
  suffices (postIso F (P ⋙ R) i).hom =
    (postIso (F ⋙ P) R i).hom ≫ whiskerRight (postIso F P i).hom R by
    exact NatTrans.congr_app this X
  have := EtaDerived.postDerived (F ⋙ P ⋙ R) (homologyFunctor E i)
  apply Functor.rightDerived_ext _
    (whiskerRight (F ⋙ P ⋙ R).rightDerivedFunctorPlusUnit (homologyFunctor E i) ≫ (Functor.associator _ _ _).hom)
    (CochainComplex.Plus.quasiIso B)
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, associator_hom_app, Category.comp_id,
    Functor.comp_obj, post_unit, raw_comp, Functor.comp_map]
  erw [post_unit_assoc (F ⋙ P) R, ← R.map_comp, post_unit, Category.assoc]
  rw [← R.map_comp]
end
section
variable {B C : Type (u+1)} [Category.{u+1} B] [Category.{u+1} C]
    {D E : Type*} [Category* D] [Category* E]
    [Abelian B] [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives B] [EnoughInjectives C]
    (L : B ⥤ C) [L.Additive] (G : C ⥤ D) [G.Additive] {F : B ⥤ D} [F.Additive]
    (R : D ⥤ E) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

def liftArrow (t : F ⟶ L ⋙ G) : derive F ⟶ derive L ⋙ derive G :=
  t.rightDerivedFunctorPlus ≫ comparison (F := L) (G := G) (Iso.refl _)

@[reassoc]
lemma liftArrow_unit (t : F ⟶ L ⋙ G) (K : CochainComplex.Plus B) :
    F.rightDerivedFunctorPlusUnit.app K ≫ (liftArrow L G t).app (Q.obj K) =
      Q.map (t.mapCochainComplexPlus.app K) ≫
        G.rightDerivedFunctorPlusUnit.app (L.mapCochainComplexPlus.obj K) ≫
          (derive G).map (L.rightDerivedFunctorPlusUnit.app K) := by
  simp only [liftArrow, NatTrans.comp_app, NatTrans.rightDerivedFunctorPlus_fac_app_assoc,
    EtaDerived.comparison_app, Iso.refl_inv, NatTrans.mapCochainComplexPlus_id, NatTrans.id_app,
    map_id, Category.id_comp]

omit [EnoughInjectives B] [EnoughInjectives C] in
lemma raw_right (t : F ⟶ L ⋙ G) (i : ℤ) (K : CochainComplex.Plus B) :
    (homologyFunctor E i).map (Q.map ((whiskerRight t R).mapCochainComplexPlus.app K)) ≫
      (rawIso G R i).hom.app (L.mapCochainComplexPlus.obj K) =
    (rawIso F R i).hom.app K ≫ R.map ((homologyFunctor D i).map (Q.map (t.mapCochainComplexPlus.app K))) := by
  let e := (isoWhiskerLeft (R.mapHomologicalComplex (.up ℤ)) (DerivedCategory.homologyFunctorFactors E i)) ≪≫
      (isoWhiskerLeft (HomologicalComplex.shortComplexFunctor D (.up ℤ) i)
        (ShortComplex.homologyFunctorIso R)) ≪≫
      isoWhiskerRight (DerivedCategory.homologyFunctorFactors D i).symm R
  exact e.hom.naturality (t.mapCochainComplexPlus.app K).hom

lemma post_arrow (t : F ⟶ L ⋙ G) (i : ℤ) (X : DerivedCategory.Plus B) :
    (homologyFunctor E i).map ((liftArrow L (G ⋙ R) (F := F ⋙ R) (whiskerRight t R)).app X) ≫
      (postIso G R i).hom.app ((derive L).obj X) =
    (postIso F R i).hom.app X ≫ R.map ((homologyFunctor D i).map ((liftArrow L G t).app X)) := by
  suffices whiskerRight (liftArrow L (G ⋙ R) (F := F ⋙ R) (whiskerRight t R)) (homologyFunctor E i) ≫
      whiskerLeft (derive L) (postIso G R i).hom =
      (postIso F R i).hom ≫ whiskerRight (liftArrow L G t) (homologyFunctor D i ⋙ R) by
    exact NatTrans.congr_app this X
  have := EtaDerived.postDerived (F ⋙ R) (homologyFunctor E i)
  apply Functor.rightDerived_ext _
    (whiskerRight (F ⋙ R).rightDerivedFunctorPlusUnit (homologyFunctor E i) ≫ (Functor.associator _ _ _).hom)
    (CochainComplex.Plus.quasiIso B)
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, associator_hom_app, Category.comp_id,
    Functor.comp_obj, post_unit_assoc, Functor.comp_map]
  rw [← map_comp_assoc, liftArrow_unit, ← R.map_comp, ← map_comp, liftArrow_unit]
  simp only [map_comp, Category.assoc]
  have h := (postIso G R i).hom.naturality (L.rightDerivedFunctorPlusUnit.app K)
  simp only [Functor.comp_map, Functor.comp_obj] at h
  rw [h, post_unit_assoc, ← Category.assoc, raw_right, Category.assoc]

open Low
variable (h : IsIso L.rightDerivedFunctorPlusUnit)

/-- Apply the derived transformation to a sheaf in degree zero and use exactness of L to identify the resulting coefficients. -/
def arrowAt (h : IsIso L.rightDerivedFunctorPlusUnit) (t : F ⟶ L ⋙ G) (X : B) (i : ℕ) :
    (higher F i).obj X ⟶ (higher G i).obj (L.obj X) :=
  (homologyFunctor D i).map (t.rightDerivedFunctorPlus.app (one X) ≫ preSingle L G h X)

lemma arrowAt_eq (t : F ⟶ L ⋙ G) (X : B) (i : ℕ) :
    arrowAt L G h t X i =
      (homologyFunctor D i).map ((liftArrow L G t).app (one X) ≫
        (derive G).map (onSingle L h X).hom) := by
  unfold arrowAt preSingle liftArrow
  rw [NatTrans.comp_app, Category.assoc]

lemma arrowAt_post (t : F ⟶ L ⋙ G) (X : B) (i : ℕ) :
    arrowAt L (G ⋙ R) h (F := F ⋙ R) (whiskerRight t R) X i ≫
      (postIso G R i).hom.app (one (L.obj X)) =
    (postIso F R i).hom.app (one X) ≫ R.map (arrowAt L G h t X i) := by
  rw [arrowAt_eq, arrowAt_eq, map_comp, map_comp, map_comp, Category.assoc]
  have hn := (postIso G R i).hom.naturality (onSingle L h X).hom
  simp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [hn, ← Category.assoc, post_arrow, Category.assoc]

variable {L G}
lemma arrowAt_precomp {F' : B ⥤ D} [F'.Additive]
    (t : F ⟶ L ⋙ G) (u : F' ⟶ F) (X : B) (i : ℕ) :
    arrowAt L G h (u ≫ t) X i =
      (homologyFunctor D i).map (u.rightDerivedFunctorPlus.app (one X)) ≫
        arrowAt L G h t X i := by
  unfold arrowAt
  rw [NatTrans.rightDerivedFunctorPlus_comp, NatTrans.comp_app, Category.assoc, map_comp]

lemma arrowAt_postcomp {G' : C ⥤ D} [G'.Additive]
    (t : F ⟶ L ⋙ G) (u : G ⟶ G') (X : B) (i : ℕ) :
    arrowAt L G' h (t ≫ whiskerLeft L u) X i =
      arrowAt L G h t X i ≫ (homologyFunctor D i).map (u.rightDerivedFunctorPlus.app (one (L.obj X))) := by
  have he : liftArrow L G' (t ≫ whiskerLeft L u) =
      liftArrow L G t ≫ whiskerLeft (derive L) u.rightDerivedFunctorPlus := by
    apply Functor.rightDerived_ext _ F.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso B)
    apply NatTrans.ext
    funext K
    simp only [NatTrans.comp_app, whiskerLeft_app, liftArrow_unit, liftArrow_unit_assoc,
      NatTrans.mapCochainComplexPlus_comp, map_comp, Category.assoc]
    have hn := u.rightDerivedFunctorPlus.naturality (L.rightDerivedFunctorPlusUnit.app K)
    erw [hn, NatTrans.rightDerivedFunctorPlus_fac_app_assoc]
    rfl
  rw [arrowAt_eq, he, NatTrans.comp_app, whiskerLeft_app, Category.assoc, ← u.rightDerivedFunctorPlus.naturality,
    arrowAt_eq, ← map_comp, Category.assoc]
end
section
open Low
variable {B C D E : Type (u+1)} [Category.{u+1} B] [Category.{u+1} C]
    [Category.{u+1} D] [Category.{u+1} E]
    [Abelian B] [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives B] [EnoughInjectives C]
    [EnoughInjectives D] [EnoughInjectives E]
    {L : B ⥤ C} {M : D ⥤ E} {G : B ⥤ D} {J : C ⥤ E}
    [L.Additive] [M.Additive] [G.Additive] [J.Additive]
    [PreservesFiniteLimits M] [PreservesFiniteColimits M]
    (hL : IsIso L.rightDerivedFunctorPlusUnit) (hM : IsIso M.rightDerivedFunctorPlusUnit)
    (β : G ⋙ M ⟶ L ⋙ J) (β' : derive G ⋙ derive M ⟶ derive L ⋙ derive J)

include hM in
omit [EnoughInjectives E] in
lemma mate_arrow (hs : ∀ K : CochainComplex.Plus B,
    let V := G.mapCochainComplexPlus.obj K
    let U := L.mapCochainComplexPlus.obj K
    (derive M).map (G.rightDerivedFunctorPlusUnit.app K) ≫ β'.app (Q.obj K) =
    (CategoryTheory.inv (M.rightDerivedFunctorPlusUnit.app V) ≫ Q.map (β.mapCochainComplexPlus.app K)) ≫
      J.rightDerivedFunctorPlusUnit.app U ≫ (derive J).map (L.rightDerivedFunctorPlusUnit.app K))
    (X : B) (i : ℕ) :
    arrowAt L J hL β X i =
      (postIso G M i).hom.app (one X) ≫ (exactHomology M i).inv.app ((derive G).obj (one X)) ≫
        (homologyFunctor E i).map (β'.app (one X) ≫ (derive J).map (onSingle L hL X).hom) := by
  have he : whiskerRight (liftArrow L J β) (homologyFunctor E i) ≫
      𝟙 _ =
      (postIso G M i).hom ≫ whiskerLeft (derive G) (exactHomology M i).inv ≫
        whiskerRight β' (homologyFunctor E i) := by
    have := EtaDerived.postDerived (G ⋙ M) (homologyFunctor E i)
    apply Functor.rightDerived_ext _
      (whiskerRight (G ⋙ M).rightDerivedFunctorPlusUnit (homologyFunctor E i) ≫ (Functor.associator _ _ _).hom)
      (CochainComplex.Plus.quasiIso B)
    apply NatTrans.ext
    funext K
    simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, associator_hom_app, Category.comp_id,
      Functor.comp_obj, post_unit_assoc]
    let V := G.mapCochainComplexPlus.obj K
    have hn := (exactHomology M i).inv.naturality (G.rightDerivedFunctorPlusUnit.app K)
    simp only [Functor.comp_obj, Functor.comp_map] at hn
    have hh : (rawIso G M i).hom.app K =
        (homologyFunctor E i).map (M.rightDerivedFunctorPlusUnit.app V) ≫
        (exactHomology M i).hom.app (Q.obj V) := (exactHomology_unit M i V).symm
    rw [← map_comp, liftArrow_unit, reassoc_of% hn, hh, Category.assoc, Iso.hom_inv_id_app_assoc, ← map_comp, hs]
    rw [← map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
  have hx := NatTrans.congr_app he (one X)
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, Category.comp_id] at hx
  rw [arrowAt_eq, map_comp, hx, map_comp, Category.assoc, Category.assoc]
end

section
open Low
variable {B C : Type (u+1)} [Category.{u+1} B] [Category.{u+1} C]
    {D E P Q' : Type*} [Category* D] [Category* E] [Category* P] [Category* Q']
    [Abelian B] [Abelian C] [Abelian D] [Abelian E] [Abelian P] [Abelian Q']
    [EnoughInjectives B] [EnoughInjectives C]
    {L : B ⥤ C} [L.Additive] {G G' : B ⥤ D} [G.Additive] [G'.Additive]
    {J : C ⥤ E} [J.Additive]
    (M : D ⥤ E) [M.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M]

lemma post_left (u : G ⟶ G') (i : ℤ) (X : DerivedCategory.Plus B) :
    (homologyFunctor E i).map ((whiskerRight u M).rightDerivedFunctorPlus.app X) ≫
      (postIso G' M i).hom.app X =
    (postIso G M i).hom.app X ≫ M.map ((homologyFunctor D i).map (u.rightDerivedFunctorPlus.app X)) := by
  suffices whiskerRight (whiskerRight u M).rightDerivedFunctorPlus (homologyFunctor E i) ≫
      (postIso G' M i).hom =
      (postIso G M i).hom ≫ whiskerRight u.rightDerivedFunctorPlus (homologyFunctor D i ⋙ M) by
    exact NatTrans.congr_app this X
  have := EtaDerived.postDerived (G ⋙ M) (homologyFunctor E i)
  apply Functor.rightDerived_ext _
    (whiskerRight (G ⋙ M).rightDerivedFunctorPlusUnit (homologyFunctor E i) ≫ (Functor.associator _ _ _).hom)
    (CochainComplex.Plus.quasiIso B)
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, associator_hom_app, Category.comp_id,
    Functor.comp_obj, post_unit_assoc, Functor.comp_map]
  rw [← map_comp_assoc, NatTrans.rightDerivedFunctorPlus_fac_app, map_comp, Category.assoc, post_unit,
    ← M.map_comp, ← map_comp, NatTrans.rightDerivedFunctorPlus_fac_app, map_comp, M.map_comp, ← Category.assoc]
  erw [raw_right (𝟭 B) G' M u i K, Category.assoc]

variable (T : P ⥤ D) (U : Q' ⥤ E) (R : Q' ⥤ P) [T.Additive] [U.Additive] [R.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    {S : B ⥤ P} {S' : C ⥤ Q'} [S.Additive] [S'.Additive]
    (h : IsIso L.rightDerivedFunctorPlusUnit)

lemma post_delta (δ : R ⋙ T ⋙ M ⟶ U) (t : S ⟶ L ⋙ S' ⋙ R) (X : B) (n : ℕ) :
    let z : S ⋙ T ⋙ M ⟶ L ⋙ S' ⋙ U :=
      whiskerRight t (T ⋙ M) ≫ whiskerLeft (L ⋙ S') δ
    arrowAt L (S' ⋙ U) h z X n ≫ (postIso S' U n).hom.app (one (L.obj X)) =
      (postIso S (T ⋙ M) n).hom.app (one X) ≫
      (T ⋙ M).map (arrowAt L (S' ⋙ R) h t X n ≫ (postIso S' R n).hom.app (one (L.obj X))) ≫
      δ.app ((higher S' n).obj (L.obj X)) := by
  let u := whiskerLeft S' δ
  let v : S ⋙ T ⋙ M ⟶ L ⋙ S' ⋙ R ⋙ T ⋙ M := whiskerRight t (T ⋙ M)
  change arrowAt L _ h (v ≫ whiskerLeft L u) X n ≫ _ = _
  rw [arrowAt_postcomp, Category.assoc, post_natural S' n δ, post_comp,
    ← Category.assoc, ← Category.assoc, ← Category.assoc]
  erw [arrowAt_post L (S' ⋙ R) (T ⋙ M) h t X n, Category.assoc, Category.assoc, ← (T ⋙ M).map_comp_assoc, Category.assoc]
  rfl

/-- Compatibility with sheafification after transposing along inverse image. The transformation δ compares two exact functors on presheaves. -/
lemma sheaf_delta (δ : R ⋙ T ⋙ M ⟶ U) (t : S ⟶ L ⋙ S' ⋙ R)
    (a : S ⋙ T ≅ G) (b : S' ⋙ U ≅ J) (β : G ⋙ M ⟶ L ⋙ J)
    (w : whiskerRight a.hom M ≫ β =
      (whiskerRight t (T ⋙ M) ≫ whiskerLeft (L ⋙ S') δ) ≫ whiskerLeft L b.hom)
    (X : B) (n : ℕ) (k : M.obj ((higher G n).obj X) ⟶ (higher J n).obj (L.obj X))
    (hk : arrowAt L J h β X n = (postIso G M n).hom.app (one X) ≫ k) :
    M.map ((postIso S T n).inv.app (one X) ≫ (higherIso a n).hom.app X) ≫ k =
    (T ⋙ M).map (arrowAt L (S' ⋙ R) h t X n ≫ (postIso S' R n).hom.app (one (L.obj X))) ≫
      δ.app ((higher S' n).obj (L.obj X)) ≫
      (postIso S' U n).inv.app (one (L.obj X)) ≫ (higherIso b n).hom.app (L.obj X) := by
  have hw := congrArg (fun z => arrowAt L J h z X n) w
  rw [arrowAt_precomp, hk, ← Category.assoc, post_left, Category.assoc] at hw
  erw [arrowAt_postcomp h _ b.hom X n] at hw
  have hd := post_delta M T U R h δ t X n
  dsimp only at hd
  rw [← cancel_epi ((postIso S (T ⋙ M) n).hom.app (one X))]
  erw [← reassoc_of% hd]
  rw [Iso.hom_inv_id_app_assoc, post_comp, M.map_comp, Category.assoc, Category.assoc (M.map ((postIso S T n).inv.app (one X))),
    ← M.map_comp_assoc, Iso.hom_inv_id_app ]
  erw [map_id, Category.id_comp]
  exact hw
end

section
variable {D E P Q' : Type*} [Category* D] [Category* E] [Category* P] [Category* Q']
    {T : P ⥤ D} {I : D ⥤ P} {U : Q' ⥤ E} {J : E ⥤ Q'} {M : D ⥤ E} {S : E ⥤ D}
    (a : T ⊣ I) (b : U ⊣ J) (m : M ⊣ S) {R : Q' ⥤ P} (α : J ⋙ R ⟶ S ⋙ I)

def delta : R ⋙ T ⋙ M ⟶ U :=
  (mateEquiv b (a.comp m)).symm (show J ⋙ R ⟶ 𝟭 E ⋙ S ⋙ I from α)

lemma delta_eq {X : P} {Y : Q'} {Z : E} (v : X ⟶ R.obj Y) (k : U.obj Y ⟶ Z) :
    (a.comp m).homEquiv _ _ ((T ⋙ M).map v ≫ (delta a b m α).app Y ≫ k) =
    v ≫ R.map (b.homEquiv _ _ k) ≫ α.app Z := by
  have h : R.map (b.unit.app Y) ≫ α.app (U.obj Y) =
      (a.comp m).unit.app _ ≫ (S ⋙ I).map ((delta a b m α).app Y) :=
    unit_mateEquiv_symm b (a.comp m) (show J ⋙ R ⟶ 𝟭 E ⋙ S ⋙ I from α) Y
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    map_comp, map_comp, Category.assoc, ← Category.assoc ((a.comp m).unit.app _), ← h, Category.assoc]
  erw [α.naturality k]

lemma delta_counit {X : D} {Y : E} (k : M.obj X ⟶ Y)
    (v : I.obj X ⟶ R.obj (J.obj Y)) (hv : v ≫ α.app Y = I.map (m.homEquiv _ _ k)) :
    M.map (a.counit.app X) ≫ k =
      (T ⋙ M).map v ≫ (delta a b m α).app (J.obj Y) ≫ b.counit.app Y := by
  apply ((a.comp m).homEquiv (I.obj X) Y).injective
  rw [delta_eq, Adjunction.homEquiv_unit b, b.right_triangle_components, map_id, Category.id_comp, hv]
  rw [Adjunction.comp_homEquiv]
  change a.homEquiv _ _ (m.homEquiv _ _ (M.map (a.counit.app X) ≫ k)) = _
  rw [m.homEquiv_naturality_left, Adjunction.homEquiv_unit a,
    map_comp, a.right_triangle_components_assoc]
  rfl

lemma delta_transpose {X : P} {Y : Q'} {Z : D} {W : E}
    (i : T.obj X ⟶ Z) (j : U.obj Y ⟶ W) (k : M.obj Z ⟶ W) (v : X ⟶ R.obj Y)
    (e : M.map i ≫ k = (T ⋙ M).map v ≫ (delta a b m α).app Y ≫ j) :
    a.homEquiv _ _ i ≫ I.map (m.homEquiv _ _ k) =
      v ≫ R.map (b.homEquiv _ _ j) ≫ α.app W := by
  rw [← delta_eq, ← e]
  rw [Adjunction.comp_homEquiv]
  change _ = a.homEquiv _ _ (m.homEquiv _ _ (M.map i ≫ k))
  rw [m.homEquiv_naturality_left,
    a.homEquiv_naturality_right]
end

section
variable (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
    [HasColimitsOfSize.{u,u} A]
    {X Y : Scheme.{u}}
variable (c : continuousChange.{u}) (s : Derived.System A c)
open Low

variable {W Z : Scheme.{u}} {p : W ⟶ X}
variable {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : p ≫ f = q ≫ g)

abbrev pre (f : X ⟶ Z) := (whiskeringLeft _ _ A).obj (change f).op
abbrev sh (X : Scheme.{u}) := presheafToSheaf X.smallEtaleTopology A
abbrev incPre (f : X ⟶ Z) := inclusion A X ⋙ pre A f

def shCounit (f : X ⟶ Z) : incPre A f ⋙ sh A Z ≅ direct A c f :=
  isoWhiskerLeft (direct A c f) (asIso (sheafificationAdjunction Z.smallEtaleTopology A).counit)

def shDelta (g : Y ⟶ Z) : pre A g ⋙ sh A Z ⋙ inverseImage A g ⟶ sh A Y :=
  delta (sheafificationAdjunction _ _) (sheafificationAdjunction _ _) (s.adj g)
    (R := pre A g) (𝟙 _)

def pArrow : incPre A f ⟶ inverseImage A p ⋙ incPre A q ⋙ pre A g :=
  whiskerRight (whiskerLeft (direct A c f) (s.adj g).unit ≫
    whiskerRight (Etale.baseChange (c := c) s.adj h) (direct A c g)) (inclusion A Z)

lemma ordinary_delta :
    whiskerRight (shCounit A c f).hom (inverseImage A g) ≫ Etale.baseChange (c := c) s.adj h =
      (whiskerRight (pArrow A c s h) (sh A Z ⋙ inverseImage A g) ≫
        whiskerLeft (inverseImage A p ⋙ incPre A q) (shDelta A c s g)) ≫
        whiskerLeft (inverseImage A p) (shCounit A c q).hom := by
  apply NatTrans.ext
  funext F
  have he := delta_counit (sheafificationAdjunction _ A) (sheafificationAdjunction _ A)
    (s.adj g) (R := pre A g) (𝟙 _) ((Etale.baseChange (c := c) s.adj h).app F)
    ((pArrow A c s h).app F) (by erw [NatTrans.id_app, Category.comp_id, Adjunction.homEquiv_unit]; rfl)
  simp only [NatTrans.comp_app, Category.assoc]
  exact he

def mateAt (F : Sh X A) (n : ℕ) :
    (inverseImage A g).obj ((Rq (A := A) c f n).obj F) ⟶
      (Rq (A := A) c q n).obj ((inverseImage A p).obj F) :=
  (pullIso A c s g n).inv.app ((push A c f).obj (one F)) ≫
    (homologyFunctor (Sh Y A) n).map ((s.bc h).app (one F) ≫
      (push A c q).map (pullOne s p F).hom)

lemma mateAt_eq (F : Sh X A) (n : ℕ) :
    letI := s.add p
    letI := s.add g
    letI := s.exactLeft g
    letI := (s.adj g).isLeftAdjoint
    arrowAt (inverseImage A p) (direct A c q) (s.law p).1 (Etale.baseChange (c := c) s.adj h) F n =
      (postIso (direct A c f) (inverseImage A g) n).hom.app (one F) ≫ mateAt A c s h F n := by
  have := s.add p
  have := s.add g
  have := s.exactLeft g
  have := (s.adj g).isLeftAdjoint
  have := s.compIso p f _ rfl
  exact mate_arrow (s.law p).1 (s.law g).1 (Etale.baseChange (c := c) s.adj h) (s.bc h)
    (derivedMate_unit (s.adj p) (s.adj g) (s.derivedAdj p) (s.derivedAdj g)
      (s.law p) (s.law g)
      ((directComp A c p f _ rfl).hom ≫ (directComp A c q g _ h).inv)
      ((s.comp p f _ rfl).hom ≫ (s.comp q g _ h).inv)
      (squareLaw (directComp A c p f _ rfl) (directComp A c q g _ h))) F n

def toRq (f : X ⟶ Z) (F : Sh X A) (n : ℕ) :
    (higher (incPre A f) n).obj F ⟶ ((Rq (A := A) c f n).obj F).obj := by
  have := EtaDerived.additiveLex (sh A Z)
  exact (sheafificationAdjunction _ _).homEquiv _ _
    ((postIso (incPre A f) (sh A Z) n).inv.app (one F) ≫
      (higherIso (shCounit A c f) n).hom.app F)

def preArrow (F : Sh X A) (n : ℕ) :
    (higher (incPre A f) n).obj F ⟶
      (pre A g).obj ((higher (incPre A q) n).obj ((inverseImage A p).obj F)) :=
  letI := s.add p
  arrowAt (inverseImage A p) (incPre A q ⋙ pre A g) (s.law p).1 (pArrow A c s h) F n ≫
    (postIso (incPre A q) (pre A g) n).hom.app (one ((inverseImage A p).obj F))

/-- Transpose back through both adjunctions to obtain the square on underlying presheaves. -/
lemma pre_square (F : Sh X A) (n : ℕ) :
    toRq A c f F n ≫ (adjointBaseChange s h n (pullIso A c s g n) F).hom =
      preArrow A c s h F n ≫ (pre A g).map (toRq A c q ((inverseImage A p).obj F) n) := by
  have := s.add p
  have := s.add g
  have := s.exactLeft g
  have := (s.adj g).isLeftAdjoint
  have := EtaDerived.additiveLex (sh A Z)
  have := EtaDerived.additiveLex (sh A Y)
  have hd := sheaf_delta (inverseImage A g) (sh A Z) (sh A Y) (pre A g)
    (s.law p).1 (shDelta A c s g) (pArrow A c s h) (shCounit A c f) (shCounit A c q)
    (Etale.baseChange (c := c) s.adj h) (ordinary_delta A c s h) F n (mateAt A c s h F n)
    (mateAt_eq A c s h F n)
  have ht := delta_transpose (sheafificationAdjunction _ A) (sheafificationAdjunction _ A)
    (s.adj g) (R := pre A g) (𝟙 _) _ _ (mateAt A c s h F n) (preArrow A c s h F n) hd
  erw [NatTrans.id_app, Category.comp_id] at ht
  exact ht


def sheafIso (f : X ⟶ Z) (n : ℕ) :
    relative A f n ⋙ sh A Z ≅ Rq (A := A) c f n := by
  have := EtaDerived.additiveLex (sh A Z)
  exact isoWhiskerRight (higherPost (inclusion A X) (pre A f) n).symm (sh A Z) ≪≫
    (higherPost (incPre A f) (sh A Z) n).symm ≪≫ higherIso (shCounit A c f) n

def valueIso (f : X ⟶ Z) (F : Sh X A) (n : ℕ) (V : Z.Etale) :
    ((higher (incPre A f) n).obj F).obj (op V) ≅ ((relative A f n).obj F).obj (op V) :=
  (atObject A V).mapIso ((postIso (inclusion A X) (pre A f) n).app (one F))

lemma toHigher_eq (f : X ⟶ Z) (F : Sh X A) (n : ℕ) (V : Z.Etale) :
    toHigher (c := c) f n (sheafIso A c f n) F V =
      (valueIso A f F n V).inv ≫ (toRq A c f F n).app (op V) := by
  have := EtaDerived.additiveLex (sh A Z)
  let a := sheafificationAdjunction Z.smallEtaleTopology A
  let d := (postIso (inclusion A X) (pre A f) n).inv.app (one F)
  let k := (postIso (incPre A f) (sh A Z) n).inv.app (one F) ≫
      (higherIso (shCounit A c f) n).hom.app F
  have he := a.homEquiv_naturality_left d k
  rw [Adjunction.homEquiv_unit] at he
  exact NatTrans.congr_app he (op V)

/-- Evaluate the map of relative presheaves using compatibility of the exact postcomposition isomorphisms with composition. -/
lemma classMap_value (V : Z.Etale) (F : Sh X A) (n : ℕ) :
    let V' := (change g).obj V
    let F' := (inverseImage A p).obj F
    (valueIso A f F n V).hom ≫ classMap A c s h V F n =
      (preArrow A c s h F n).app (op V) ≫ (valueIso A q F' n V').hom := by
  intro V' F'
  have := s.add p
  let i := (postIso (incPre A f) (atObject A V) n).app (one F)
  let j := (postIso (inclusion A X) (atObject A ((change f).obj V)) n).app (one F)
  let k := (postIso (inclusion A W) (atObject A ((change q).obj V')) n).app (one F')
  have he : i.hom ≫ (valueIso A f F n V).hom = j.hom :=
    (post_comp (pre A f) (atObject A V) (inclusion A X) n (one F)).symm
  let l := (postIso (incPre A q ⋙ pre A g) (atObject A V) n).app (one F')
  let m := (postIso (incPre A q) (pre A g) n).app (one F')
  have hk : k.hom = l.hom ≫ (atObject A V).map m.hom ≫ (valueIso A q F' n V').hom := by
    have e := post_comp (pre A q) (atObject A V') (inclusion A W) n (one F')
    have e' := post_comp (pre A g) (atObject A V) (incPre A q) n (one F')
    rw [← Category.assoc]
    exact e.trans (congrArg (fun z => z ≫ (valueIso A q F' n V').hom) e')
  let u := arrowAt (inverseImage A p) (incPre A q ⋙ pre A g) (s.law p).1 (pArrow A c s h) F n
  let v := arrowAt (inverseImage A p) (evalFun A ((change q).obj V')) (s.law p).1
    (baseSections A c s h V) F n
  have hv : v ≫ l.hom = i.hom ≫ (atObject A V).map u :=
    arrowAt_post (inverseImage A p) (incPre A q ⋙ pre A g) (atObject A V)
      (s.law p).1 (pArrow A c s h) F n
  change _ ≫ j.inv ≫ v ≫ k.hom = (atObject A V).map (u ≫ m.hom) ≫ _
  rw [← cancel_epi i.hom, ← Category.assoc, he, j.hom_inv_id_assoc, hk,
    ← Category.assoc, hv, map_comp, Category.assoc, Category.assoc]
lemma sheaf_square (h : p ≫ f = q ≫ g) (n : ℕ) (F : Sh X A) (V : Z.Etale) :
    toHigher (c := c) f n (sheafIso A c f n) F V ≫
        (adjointBaseChange s h n (pullIso A c s g n) F).hom.app (op V) =
      classMap A c s h V F n ≫
        toHigher (c := c) q n (sheafIso A c q n) ((inverseImage A p).obj F) ((change g).obj V) := by

  have hs := NatTrans.congr_app (pre_square A c s h F n) (op V)
  change (toRq A c f F n).app (op V) ≫ _ =
    (preArrow A c s h F n).app (op V) ≫ (toRq A c q ((inverseImage A p).obj F) n).app (op ((change g).obj V)) at hs
  rw [toHigher_eq, toHigher_eq, ← cancel_epi (valueIso A f F n V).hom,
    Category.assoc, Iso.hom_inv_id_assoc, hs, ← Category.assoc (valueIso A f F n V).hom,
    classMap_value A c s h V F n, Category.assoc, Iso.hom_inv_id_assoc]

lemma compareAll (_a : imageLaws A) (ex : exactShriek A) (n : ℕ) : comparisons s n := by
  refine ⟨fun i => globalComp A c s i, fun U => evalIso A c s ex U n,
    fun i => sheafIso A c i n, fun i => pullIso A c s i n, ?_, ?_, ?_⟩
  · intro Y Z i K
    have := s.add i
    have := s.exactLeft i
    have := (s.adj i).isLeftAdjoint
    exact exactHomology_unit (inverseImage A i) n K
  · intro X U' U t F
    exact restriction A c s ex t F (globalComp A c s t.left) n
  · intro W X Y Z p q f g h F V
    have hs := sheaf_square A c s h.w n F V
    rw [classMap_eq A c s h.w ex, Category.assoc, Category.assoc] at hs
    exact hs

lemma allLaws (a : imageLaws A) (ex : exactShriek A) : laws A c s := by
  refine ⟨fun g _ => ⟨(a.2.2 g).2.1, ex g⟩, compareAll A c s a ex, fun n hn F => zeroClasses A n hn F, ?_⟩
  intro W X Y Z p q f g _ h
  exact derivedSquare h A c s ex
end

theorem groups : Specs.GeoVolumeTwo.EtaSlice.groups.{u} :=
  fun c s => allLaws _ c s EtaImages.groups.1 EtaImages.groups.2

theorem modules : Specs.GeoVolumeTwo.EtaSlice.modules.{u} :=
  fun R _ c s => allLaws _ c s (EtaImages.modules R).1 (EtaImages.modules R).2

end GeoVolumeTwo.EtaSlice
