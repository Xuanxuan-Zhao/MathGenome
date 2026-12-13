import Mathlib.Algebra.Homology.ModelCategory.Injective
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsorCoh
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPicFrameSheaf
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPicTransitionDescent
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite
open SchemeFoundations.LineBundleSpecs
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.Etale.Picard
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaPic
section ResolutionMaps
open CategoryTheory.Limits DerivedCategory.Plus GeoVolumeTwo.Etale.Derived CategoryTheory.Functor
section
open HomotopicalAlgebra CochainComplex.Plus.modelCategoryQuillen
variable {D : Type*} [Category* D] [Abelian D] {M : D}

lemma extend_to_injective
    {A B T : CochainComplex.Plus D} (i : A ⟶ B) (t : A ⟶ T)
    (hi : QuasiIso i.hom) (hm : Mono i.hom) (ht : ∀ n, Injective (T.obj.X n)) :
    ∃ l : B ⟶ T, i ≫ l = t := by
  have : Mono i := (CochainComplex.Plus.ι D).mono_of_mono_map hm
  have : WeakEquivalence i := (CochainComplex.Plus.modelCategoryQuillen.weakEquivalence_iff i).mpr hi
  have : IsFibrant T := (CochainComplex.Plus.modelCategoryQuillen.isFibrant_iff T).mpr ht
  let sq : CommSq t i (terminal.from T) (terminal.from B) := ⟨by simp⟩
  exact ⟨sq.lift, sq.fac_left⟩

lemma mono_augmentation (I : InjectiveResolution M) : Mono I.ι' := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  by_cases hn : n = 0
  · subst n
    rw [I.ι'_f_zero]
    infer_instance
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).mono _
end

section
variable {D E B : Type*} [Category* D] [Category* E] [Category* B]
    [Abelian D] [Abelian E] [Abelian B] [EnoughInjectives D] [EnoughInjectives E]
    {R : D ⥤ E} [R.Additive] {G : E ⥤ B} [G.Additive] {H : D ⥤ B} [H.Additive]
    (e : R ⋙ G ≅ H) {I : CochainComplex.Plus E} {J : CochainComplex.Plus D}
    (l : I ⟶ R.mapCochainComplexPlus.obj J)

def liftOnSections :
    G.mapCochainComplexPlus.obj I ⟶ H.mapCochainComplexPlus.obj J :=
  G.mapCochainComplexPlus.map l ≫ e.hom.mapCochainComplexPlus.app J

def derivedSectionMap [IsIso (comparison e)] :
    (derive G).obj (Q.obj I) ⟶ (derive H).obj (Q.obj J) :=
  (derive G).map (Q.map l ≫ R.rightDerivedFunctorPlusUnit.app J) ≫
    inv ((comparison e).app (Q.obj J))

lemma liftOnSections_unit [IsIso (comparison e)] :
    G.rightDerivedFunctorPlusUnit.app I ≫ derivedSectionMap e l =
      Q.map (liftOnSections e l) ≫ H.rightDerivedFunctorPlusUnit.app J := by
  unfold derivedSectionMap liftOnSections
  rw [← Category.assoc, IsIso.comp_inv_eq, Category.assoc, EtaDerived.comparison_app,
    Q.map_comp, Category.assoc, ← Q.map_comp_assoc (e.hom.mapCochainComplexPlus.app J)]
  have h : e.hom.mapCochainComplexPlus.app J ≫ e.inv.mapCochainComplexPlus.app J = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp, e.hom_inv_id,
      NatTrans.mapCochainComplexPlus_id]
    rfl
  erw [h, Q.map_id, Category.id_comp, (derive G).map_comp, ← Category.assoc,
    ← G.rightDerivedFunctorPlusUnit.naturality, Category.assoc]
  rfl

lemma liftOnSections_aug [IsIso (comparison e)]
    {M : CochainComplex.Plus E} {N : CochainComplex.Plus D}
    (i : M ⟶ I) (j : N ⟶ J)
    (a : Q.obj M ⟶ (derive R).obj (Q.obj N))
    (ha : a ≫ (derive R).map (Q.map j) =
      Q.map (i ≫ l) ≫ R.rightDerivedFunctorPlusUnit.app J) :
    ((derive G).map a ≫ inv ((comparison e).app (Q.obj N))) ≫ (derive H).map (Q.map j) =
    (derive G).map (Q.map i) ≫ derivedSectionMap e l := by
  unfold derivedSectionMap
  have hn := (inv (comparison e)).naturality (Q.map j)
  simp only [NatIso.isIso_inv_app, CategoryTheory.Functor.comp_map] at hn
  rw [Category.assoc, ← hn, ← Category.assoc,
    ← map_comp, ha, Q.map_comp, Category.assoc, map_comp, Category.assoc]
end

section
open HomologicalComplex
variable {D E B : Type*} [Category* D] [Category* E] [Category* B]
    [Abelian D] [Abelian E] [Abelian B] [EnoughInjectives D] [EnoughInjectives E]
    {R : D ⥤ E} [R.Additive] {G : E ⥤ B} [G.Additive] {H : D ⥤ B} [H.Additive]
    (e : R ⋙ G ≅ H) [IsIso (comparison e)] {I : CochainComplex.Plus E} {J : CochainComplex.Plus D}
    (l : I ⟶ R.mapCochainComplexPlus.obj J)

abbrev homUnit (G : E ⥤ B) [G.Additive] (I : CochainComplex.Plus E) (n : ℤ) :=
  (DerivedCategory.homologyFunctorFactors B n).inv.app (G.mapCochainComplexPlus.obj I).obj ≫
    (homologyFunctor B n).map (G.rightDerivedFunctorPlusUnit.app I)

lemma liftOnSections_homology (n : ℤ) :
    homUnit G I n ≫ (homologyFunctor B n).map (derivedSectionMap e l) =
    homologyMap (liftOnSections e l).hom n ≫ homUnit H J n := by
  let t := (DerivedCategory.homologyFunctorFactors B n).inv
  have h : t.app (G.mapCochainComplexPlus.obj I).obj ≫
      (homologyFunctor B n).map (Q.map (liftOnSections e l)) =
      homologyMap (liftOnSections e l).hom n ≫ t.app (H.mapCochainComplexPlus.obj J).obj :=
    (t.naturality (liftOnSections e l).hom).symm
  unfold homUnit
  rw [Category.assoc, ← map_comp, liftOnSections_unit, map_comp, ← Category.assoc, h,
    Category.assoc]

lemma liftOnSections_aug_homology (n : ℤ)
    {M : CochainComplex.Plus E} {N : CochainComplex.Plus D}
    (i : M ⟶ I) (j : N ⟶ J) (a : Q.obj M ⟶ (derive R).obj (Q.obj N))
    (ha : a ≫ (derive R).map (Q.map j) =
      Q.map (i ≫ l) ≫ R.rightDerivedFunctorPlusUnit.app J) :
    (homologyFunctor B n).map ((derive G).map a ≫ inv ((comparison e).app (Q.obj N))) ≫
      (homologyFunctor B n).map ((derive H).map (Q.map j)) =
    (homologyFunctor B n).map ((derive G).map (Q.map i)) ≫
      (homologyFunctor B n).map (derivedSectionMap e l) := by
  rw [← map_comp, liftOnSections_aug e l i j a ha, map_comp]
end

open Low
section
variable {D E : Type (u+1)} [Category.{u+1} D] [Category.{u+1} E]
    [Abelian D] [Abelian E] [EnoughInjectives D] [EnoughInjectives E]
    {L : E ⥤ D} {R : D ⥤ E} [L.Additive] [R.Additive]
    (a : L ⊣ R) (b : derive L ⊣ derive R) (hc : compatible a b)
    {M : E} {N : D} (f : L.obj M ⟶ N)

def singleArrow : L.mapCochainComplexPlus.obj (stalkComplex M) ⟶ stalkComplex N :=
  (EtaSlice.singleMove L M).hom ≫
    ObjectProperty.homMk ((CochainComplex.singleFunctor D 0).map f)

def adjArrow : stalkComplex M ⟶ R.mapCochainComplexPlus.obj (stalkComplex N) :=
  (EtaDerived.complexAdj a).homEquiv _ _ (singleArrow f)

omit [EnoughInjectives D] [EnoughInjectives E] in
lemma adjArrow_zero : (adjArrow a f).hom.f 0 = a.homEquiv _ _ f := by
  change a.unit.app M ≫ R.map (((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app M).f 0 ≫
      ((HomologicalComplex.single D (.up ℤ) 0).map f).f 0) = _
  simp [HomologicalComplex.single_map_f_self, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq, Adjunction.homEquiv_unit]
  erw [R.map_id, R.map_id, Category.id_comp, Category.comp_id]

lemma adjArrow_derived :
    b.homEquiv _ _ ((onSingle L hc.1 M).hom ≫ (singleFunctor _ 0).map f) =
    Q.map (adjArrow a f) ≫ R.rightDerivedFunctorPlusUnit.app (stalkComplex N) := by
  have := hc.1
  refine Eq.trans ?_ (EtaSlice.adjOnComplex a b hc (singleArrow f))
  apply congrArg (b.homEquiv _ _)
  unfold singleArrow
  rw [Q.map_comp, ← Category.assoc]
  rfl

lemma adjArrow_aug {I : CochainComplex.Plus E} {J : CochainComplex.Plus D}
    (i : stalkComplex M ⟶ I) (j : stalkComplex N ⟶ J)
    (l : I ⟶ R.mapCochainComplexPlus.obj J)
    (hl : i ≫ l = adjArrow a f ≫ R.mapCochainComplexPlus.map j) :
    b.homEquiv _ _ ((onSingle L hc.1 M).hom ≫ (singleFunctor _ 0).map f) ≫
      (derive R).map (Q.map j) = Q.map (i ≫ l) ≫ R.rightDerivedFunctorPlusUnit.app J := by
  rw [adjArrow_derived a b hc, hl, Q.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun x => Q.map (adjArrow a f) ≫ x)
    (R.rightDerivedFunctorPlusUnit.naturality j).symm

end

section
open HomologicalComplex
variable {X Y : Scheme.{u}} {M : AbSheaf Y} {N : AbSheaf X}
    {R : AbSheaf X ⥤ AbSheaf Y} [R.Additive]
    (e : R ⋙ Γ Y ≅ Γ X) [IsIso (comparison e)]
    (I : InjectiveResolution M) (J : InjectiveResolution N)
    (l : K I ⟶ R.mapCochainComplexPlus.obj (K J))

lemma map_rep (a : Low.one M ⟶ (derive R).obj (Low.one N))
    (ha : a ≫ (derive R).map (Q.map (ObjectProperty.homMk J.ι' : Low.stalkComplex N ⟶ K J)) =
      Q.map ((ObjectProperty.homMk I.ι' : Low.stalkComplex M ⟶ K I) ≫ l) ≫
        R.rightDerivedFunctorPlusUnit.app (K J))
    (z : (C I).X 1) (h : H1 M) (hz : Represents I z h) :
    Represents J ((liftOnSections e l).hom.f 1 z)
      ((homologyFunctor AddCommGrpCat.{u} (1 : ℤ)).map
        ((derive (Γ Y)).map a ≫ inv ((comparison e).app (Low.one N))) h) := by
  obtain ⟨y,rfl,hy⟩ := hz
  let i : Low.stalkComplex M ⟶ K I := ObjectProperty.homMk I.ι'
  let j : Low.stalkComplex N ⟶ K J := ObjectProperty.homMk J.ι'
  have nat := liftOnSections_aug_homology e l 1 i j a ha
  refine ⟨cyclesMap (liftOnSections e l).hom 1 y, ?_, ?_⟩
  · rw [← ConcreteCategory.comp_apply, cyclesMap_i]
    rfl
  · have k := ConcreteCategory.congr_hom nat h
    simp only [ConcreteCategory.comp_apply] at k
    refine k.trans ?_
    rw [hy]
    have g := ConcreteCategory.congr_hom (liftOnSections_homology e l 1) ((C I).homologyπ 1 y)
    simp only [ConcreteCategory.comp_apply] at g
    refine g.trans ?_
    exact congrArg (homUnit (Γ X) (K J) 1)
      (ConcreteCategory.congr_hom (homologyπ_naturality (liftOnSections e l).hom 1) y)
end

section
variable {X Y : Scheme.{u}} {M : AbSheaf Y} {N : AbSheaf X}
    {L : AbSheaf Y ⥤ AbSheaf X} {R : AbSheaf X ⥤ AbSheaf Y}
    [L.Additive] [R.Additive] (a : L ⊣ R)
    (b : derive L ⊣ derive R) (hc : compatible a b)
    (e : R ⋙ Γ Y ≅ Γ X) [IsIso (comparison e)]
    (I : InjectiveResolution M) (J : InjectiveResolution N)
    (p : L.obj M ⟶ N)

lemma strictComparison [R.PreservesInjectiveObjects] :
    ∃ l : K I ⟶ R.mapCochainComplexPlus.obj (K J),
      Torsors.inc I ≫ l.hom.f 0 = a.homEquiv _ _ p ≫ R.map (Torsors.inc J) ∧
      ∀ z h, Represents I z h →
        Represents J ((liftOnSections e l).hom.f 1 z)
          ((homologyFunctor AddCommGrpCat.{u} (1 : ℤ)).map
            ((derive (Γ Y)).map (b.homEquiv _ _
              ((Low.onSingle L hc.1 M).hom ≫ (singleFunctor _ 0).map p)) ≫
              inv ((comparison e).app (Low.one N))) h) := by
  let i : Low.stalkComplex M ⟶ K I := ObjectProperty.homMk I.ι'
  let j : Low.stalkComplex N ⟶ K J := ObjectProperty.homMk J.ι'
  obtain ⟨l,hl⟩ := extend_to_injective i
    (adjArrow a p ≫ R.mapCochainComplexPlus.map j)
    (inferInstanceAs (QuasiIso I.ι')) (mono_augmentation I)
    (fun n => R.injective_obj (J.cochainComplex.X n))
  refine ⟨l, ?_, map_rep e I J l _ (adjArrow_aug a b hc p i j l hl)⟩
  have h := congrArg (fun z => z.hom.f 0) hl
  change I.ι'.f 0 ≫ l.hom.f 0 = (adjArrow a p).hom.f 0 ≫ R.map (J.ι'.f 0) at h
  rw [I.ι'_f_zero, J.ι'_f_zero, adjArrow_zero] at h
  simp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
    eqToIso_refl, Iso.refl_hom, Category.id_comp] at h
  exact h
end
section
variable {X Y : Scheme.{u}} {d : rootsDescent.{u}} {c : continuousChange.{u}}
    (s : Derived.System AddCommGrpCat.{u} c)
    (f : X ⟶ Y) (hf : IsIso (Derived.comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))
    (I : InjectiveResolution (Gm d Y)) (J : InjectiveResolution (Gm d X))
structure PullComparison where
  g : I.cochainComplex.X 0 ⟶ (direct AddCommGrpCat c f).obj (J.cochainComplex.X 0)
  r : I.cochainComplex.X 1 ⟶ (direct AddCommGrpCat c f).obj (J.cochainComplex.X 1)
  aug : Torsors.inc I ≫ g = rootsDirect d c f 0 ≫ (direct AddCommGrpCat c f).map (Torsors.inc J)
  comm : g ≫ (direct AddCommGrpCat c f).map (J.cochainComplex.d 0 1) = I.cochainComplex.d 0 1 ≫ r
  classes : ∀ z h, Represents I z h →
    Represents J ((J.cochainComplex.X 1).obj.map (Slice.overIdentity f).inv.op
      (r.hom.app (op (topObj Y)) z))
      (Slice.pullCohomology s f hf (rootsPull (c := c) d s.adj f 0) 1 h)


lemma resolutionComparison : Nonempty (PullComparison s f hf I J) := by
  have := s.add f
  have := s.inj f
  obtain ⟨l, hl, h⟩ := strictComparison (s.adj f) (s.derivedAdj f) (s.law f)
    (Slice.sectionsIso AddCommGrpCat c f) I J (rootsPull (c := c) d s.adj f 0)
  refine ⟨⟨l.hom.f 0, l.hom.f 1, ?_, l.hom.comm 0 1, ?_⟩⟩
  · unfold rootsPull at hl
    rw [Equiv.apply_symm_apply] at hl
    exact hl
  · exact h
end

end ResolutionMaps

section FrameCalculus
variable {X Y : Scheme.{u}} {d : rootsDescent.{u}}
  {P Q : Torsor (Gm d X)} {L K : LineBundle X}

open private unitHom_ext_top pullbackSection_map from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

lemma frame_ext {M : X.Modules} {e f : Frame M} (h : value e = value f) : e = f :=
  Iso.ext (unitHom_ext_top h)

lemma bases_equivalent (p : Bases P L) (q : Bases Q L) : Equivalent P Q := by
  obtain ⟨e, ne, ae⟩ := p
  obtain ⟨b, nb, ab⟩ := q
  let a (U : X.Etale) := (e U).trans (b U).symm
  have ha (U : X.Etale) (x : Pts P U) : b U (a U x) = e U x :=
    (b U).apply_symm_apply _
  let i : P.carrier.obj ≅ Q.carrier.obj := NatIso.ofComponents
    (fun U => (a U.unop).toIso) (by
      intro U V g
      ext x
      apply (b V.unop).injective
      apply frame_ext
      change value (b V.unop (a _ (res P g.unop x))) =
        value (b V.unop (res Q g.unop (a _ x)))
      rw [ha, ne, nb, ha])
  refine ⟨ObjectProperty.isoMk _ i, ?_⟩
  intro U c x
  apply (b U).injective
  apply frame_ext
  change value (b U (a _ (P.act c x))) = value (b U (Q.act c (a _ x)))
  rw [ha, ae, ab, ha]

lemma bases_precomp (p : Equivalent P Q) (q : Bases Q L) : Bases P L := by
  obtain ⟨i, ai⟩ := p
  obtain ⟨b, nb, ab⟩ := q
  refine ⟨fun U => (((sheafToPresheaf _ _).mapIso i).app (op U)).toEquiv.trans (b U), ?_, ?_⟩
  · intro U V f x
    change value (b V (i.hom.hom.app _ (res P f x))) = _
    have t := ConcreteCategory.congr_hom (i.hom.hom.naturality f.op) x
    exact (congrArg (fun y => value (b V y)) t).trans (nb f _)
  · intro U c x
    change value (b U (i.hom.hom.app _ (P.act c x))) = _
    rw [ai]
    exact ab _ _ _

lemma bases_iso (p : Bases P L) (i : L.val ≅ K.val) : Bases P K := by
  obtain ⟨b, nb, ab⟩ := p
  let j (U : X.Etale) := (Scheme.Modules.pullback U.hom).mapIso i
  let a (U : X.Etale) : Frame ((Scheme.Modules.pullback U.hom).obj L.val) ≃
      Frame ((Scheme.Modules.pullback U.hom).obj K.val) :=
    ⟨fun x => x ≪≫ j U, fun x => x ≪≫ (j U).symm, by intro x; simp, by intro x; simp⟩
  have va (U : X.Etale) (x) : value (a U x) = (j U).hom.app ⊤ (value x) := rfl
  refine ⟨fun U => (b U).trans (a U), ?_, ?_⟩
  · intro U V f x
    simp only [Equiv.trans_apply, va, nb]
    let t := (Scheme.Modules.pullbackComp f.left U.hom ≪≫
      Scheme.Modules.pullbackCongr f.w).hom
    have n := congrArg (fun z => z.app ⊤
      (SchemeFoundations.LineBundles.pullbackSection f.left (value (b U x))))
      (t.naturality i.hom).symm
    refine n.trans ?_
    exact congrArg ((t.app K.val).app ⊤) (pullbackSection_map f.left (j U).hom ⊤ _)
  · intro U c x
    simp only [Equiv.trans_apply, va, ab]
    exact ((j U).hom.app_smul _ _)

open SchemeFoundations.LineBundles (tensorIso tensorUnitLeft tensorMap_section
  pullbackTensorHom isIso_pullbackTensorHom pullbackSection pullbackTensorHom_section)
open private tensorUnitLeft_section tensorSection_smul pullbackTensorHom_comp
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

def productFrame {M N : X.Modules} (a : Frame M) (b : Frame N) :
    Frame (tensor M N) := (tensorUnitLeft (unit X)).symm ≪≫ tensorIso a b

lemma value_product {M N : X.Modules} (a : Frame M) (b : Frame N) :
    value (productFrame a b) = tensorSection M N ⊤ (value a) (value b) := by
  have h := (tensorUnitLeft_section (unit X) ⊤ (1 : Γ(X, ⊤)) (1 : Γ(X, ⊤))).trans
    (one_smul _ _)
  have k := congrArg ((tensorUnitLeft (unit X)).inv.app ⊤) h
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    Iso.hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at k
  change (tensorIso a b).hom.app ⊤ ((tensorUnitLeft (unit X)).inv.app ⊤ _) = _
  rw [← k]
  exact tensorMap_section a.hom b.hom ⊤ _ _


lemma transport_tensor {Z : Scheme.{u}} (p : Y ⟶ X) (q : Z ⟶ Y) (r : Z ⟶ X)
    (w : q ≫ p = r) (M N : X.Modules)
    (s : Γ((Scheme.Modules.pullback p).obj (tensor M N), ⊤))
    (a : Γ((Scheme.Modules.pullback p).obj M, ⊤))
    (b : Γ((Scheme.Modules.pullback p).obj N, ⊤))
    (h : (pullbackTensorHom p M N).app ⊤ s = tensorSection _ _ ⊤ a b) :
    let t := (Scheme.Modules.pullbackComp q p ≪≫ Scheme.Modules.pullbackCongr w).hom
    (pullbackTensorHom r M N).app ⊤
      ((t.app (tensor M N)).app ⊤ (pullbackSection q s)) =
      tensorSection _ _ ⊤ ((t.app M).app ⊤ (pullbackSection q a))
        ((t.app N).app ⊤ (pullbackSection q b)) := by
  subst r
  change (pullbackTensorHom (q ≫ p) M N).app ⊤
      (((Scheme.Modules.pullbackComp q p).hom.app (tensor M N)).app ⊤ (pullbackSection q s)) =
    tensorSection _ _ ⊤ (((Scheme.Modules.pullbackComp q p).hom.app M).app ⊤ (pullbackSection q a))
      (((Scheme.Modules.pullbackComp q p).hom.app N).app ⊤ (pullbackSection q b))
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    pullbackTensorHom_comp, Iso.hom_inv_id_app_assoc]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  let e := (Scheme.Modules.pullbackComp q p).hom
  let k := SchemeFoundations.LineBundles.tensorMap (e.app M) (e.app N)
  have t := (pullbackSection_map q (pullbackTensorHom p M N) ⊤ s).trans
    (congrArg (pullbackSection q) h)
  have u := (congrArg ((pullbackTensorHom q ((Scheme.Modules.pullback p).obj M)
      ((Scheme.Modules.pullback p).obj N)).app ⊤) t).trans
    (pullbackTensorHom_section q _ _ ⊤ a b)
  exact (congrArg (k.app ⊤) u).trans
    (tensorMap_section (e.app M) (e.app N) ⊤ (pullbackSection q a) (pullbackSection q b))

def tensorComparison (L K : LineBundle X) (p : Y ⟶ X) :=
  @asIso _ _ _ _ (pullbackTensorHom p L.val K.val) (isIso_pullbackTensorHom p L.2 K.2)

lemma bases_product {R : Torsor (Gm d X)} {h : IsLineBundle (tensor L.val K.val)}
    (p : Bases P L) (q : Bases Q K) (r : Bases R ⟨_, h⟩) : Contracted P Q R := by
  obtain ⟨a, na, aa⟩ := p
  obtain ⟨b, nb, ab⟩ := q
  obtain ⟨c, nc, ac⟩ := r
  let j (U : X.Etale) := tensorComparison L K U.hom
  let m (U : X.Etale) (x : Pts P U) (y : Pts Q U) :=
    (c U).symm (productFrame (a U x) (b U y) ≪≫ (j U).symm)
  have hm (U : X.Etale) (x y) :
      (j U).hom.app ⊤ (value (c U (m U x y))) =
      tensorSection _ _ ⊤ (value (a U x)) (value (b U y)) := by
    unfold m
    rw [Equiv.apply_symm_apply, ← value_product]
    change (j U).hom.app ⊤ ((j U).inv.app ⊤ _) = _
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      Iso.inv_hom_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    rfl
  have inj (U : X.Etale) : Function.Injective ((j U).hom.app ⊤) := by
    intro x y he
    have t := congrArg ((j U).inv.app ⊤) he
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id, Scheme.Modules.Hom.id_app,
      ConcreteCategory.id_apply, ConcreteCategory.id_apply] at t
  refine ⟨m, ?_, ?_⟩
  · intro U V f x y
    apply (c V).injective
    apply frame_ext
    apply inj
    rw [hm, nc, na, nb]
    exact transport_tensor U.hom f.left V.hom f.w L.val K.val _ _ _ (hm U x y)
  · intro U g k x y
    apply (c U).injective
    apply frame_ext
    apply inj
    rw [hm, aa, ab, ac, Scheme.Modules.Hom.app_smul, hm]
    exact tensorSection_smul ⊤ (X := U.left)
      (M := (Scheme.Modules.pullback U.hom).obj L.val)
      (N := (Scheme.Modules.pullback U.hom).obj K.val)
      (Additive.toMul (show Roots 0 U.left from g)).val.val
      (Additive.toMul (show Roots 0 U.left from k)).val.val
      (value (a U x)) (value (b U y))

open private globalSectionEquiv pullbackUnitIso_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open SchemeFoundations.LineBundles (pullbackUnitIso)

def scalarEnd (r : Γ(X, ⊤)) : unit X ⟶ unit X :=
  ((SheafOfModules.unitHomEquiv (show SheafOfModules X.ringCatSheaf from unit X)).trans
    (globalSectionEquiv (unit X))).symm r

lemma scalarEnd_one (r : Γ(X, ⊤)) : (scalarEnd r).app ⊤ (1 : Γ(X, ⊤)) = r :=
  ((SheafOfModules.unitHomEquiv (show SheafOfModules X.ringCatSheaf from unit X)).trans
    (globalSectionEquiv (unit X))).apply_symm_apply r

lemma unit_apply {M : X.Modules} (f : unit X ⟶ M) (r : Γ(X, ⊤)) :
    f.app ⊤ r = r • f.app ⊤ (1 : Γ(X, ⊤)) := by
  exact (congrArg (f.app ⊤) (mul_one r).symm).trans (f.app_smul r (1 : Γ(X, ⊤)))

lemma scalarEnd_inv (r s : Γ(X, ⊤)) (h : r * s = 1) :
    scalarEnd r ≫ scalarEnd s = 𝟙 _ := by
  apply unitHom_ext_top
  change (scalarEnd s).app ⊤ ((scalarEnd r).app ⊤ (1 : Γ(X, ⊤))) = (1 : Γ(X, ⊤))
  rw [scalarEnd_one, unit_apply, scalarEnd_one]
  exact h

def scalarIso (r : Roots 0 X) : Frame (unit X) where
  hom := scalarEnd r.toMul.val.val
  inv := scalarEnd (r.toMul.val⁻¹).val
  hom_inv_id := scalarEnd_inv _ _ (Units.val_inv _)
  inv_hom_id := scalarEnd_inv _ _ (Units.inv_val _)

variable {M : X.Modules}
def scale (r : Roots 0 X) (e : Frame M) := scalarIso r ≪≫ e

lemma value_scale (r : Roots 0 X) (e : Frame M) :
    value (scale r e) = r.toMul.val.val • value e := by
  change e.hom.app ⊤ ((scalarEnd r.toMul.val.val).app ⊤ (1 : Γ(X, ⊤))) = _
  rw [scalarEnd_one]
  exact unit_apply _ _

lemma unit_mul (a b : Frame (unit X)) :
    @HMul.hMul Γ(X, ⊤) Γ(X, ⊤) Γ(X, ⊤) _ (value a) (value b) = value (a ≪≫ b) :=
  (unit_apply b.hom (value a)).symm

def coefficient (a : Frame (unit X)) : Roots 0 X :=
  Additive.ofMul ⟨⟨value a, value a.symm,
    (unit_mul a a.symm).trans (by rw [Iso.self_symm_id]; rfl),
    (unit_mul a.symm a).trans (by rw [Iso.symm_self_id]; rfl)⟩,
    (mem_rootsOfUnity _ _).mpr (pow_zero _)⟩

lemma principal (e : Frame M) : Function.Bijective (fun r => scale r e) := by
  have left (r : Roots 0 X) : coefficient (scale r e ≪≫ e.symm) = r := by
    simp only [scale, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact scalarEnd_one _
  have right (a : Frame M) : scale (coefficient (a ≪≫ e.symm)) e = a := by
    have eq (b : Frame (unit X)) : scalarIso (coefficient b) = b :=
      frame_ext (scalarEnd_one (value b))
    simp only [scale, eq, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  exact ⟨Function.LeftInverse.injective (g := fun a => coefficient (a ≪≫ e.symm)) left,
    fun a => ⟨_, right a⟩⟩

def pullFrame (f : Y ⟶ X) (a : Frame M) :
    Frame ((Scheme.Modules.pullback f).obj M) :=
  (pullbackUnitIso f).symm ≪≫ (Scheme.Modules.pullback f).mapIso a

lemma value_pullFrame (f : Y ⟶ X) (a : Frame M) :
    value (pullFrame f a) = pullbackSection f (value a) := by
  have h : (pullbackUnitIso f).hom.app ⊤ (pullbackSection f (M := unit X) (U := ⊤) (1 : Γ(X, ⊤))) = (1 : Γ(Y, ⊤)) :=
    (pullbackUnitIso_section f ⊤ (1 : Γ(X, ⊤))).trans (map_one (f.app ⊤).hom)
  have k := congrArg ((pullbackUnitIso f).inv.app ⊤) h
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    Iso.hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at k
  change ((Scheme.Modules.pullback f).map a.hom).app ⊤
    ((pullbackUnitIso f).inv.app ⊤ (1 : Γ(Y, ⊤))) = _
  rw [← k]
  exact pullbackSection_map f a.hom ⊤ _

section Triangles
open Scheme.Modules
open private pullbackSection_comp_hom from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
variable {Z W : Scheme.{u}}

def tri (q : Z ⟶ Y) (p : Y ⟶ X) (r : Z ⟶ X) (w : q ≫ p = r) (M : X.Modules) :=
  (pullbackComp q p ≪≫ pullbackCongr w).app M

lemma tri_assoc (a : W ⟶ Z) (b : Z ⟶ Y) (p : Y ⟶ X)
    (q : Z ⟶ X) (c : W ⟶ Y) (r : W ⟶ X)
    (hb : b ≫ p = q) (ha : a ≫ b = c) (h : a ≫ q = r) (k : c ≫ p = r)
    (M : X.Modules) :
    (pullback a).map (tri b p q hb M).hom ≫ (tri a q r h M).hom =
      (tri a b c ha ((pullback p).obj M)).hom ≫ (tri c p r k M).hom := by
  subst q c r
  have t := NatTrans.congr_app (pseudofunctor_associativity a b p) M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp] at t
  apply (cancel_epi ((pullback a).map ((pullbackComp b p).inv.app M))).mp
  apply (cancel_epi ((pullbackComp a (b ≫ p)).inv.app M)).mp
  simp only [tri, Iso.app_hom, Iso.trans_hom, pullbackCongr, eqToIso_refl, Iso.refl_hom,
    Category.comp_id, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [(pullback a).map_id, Category.id_comp, Iso.inv_hom_id_app, t]
  rfl

def stepSec (q : Z ⟶ Y) (p : Y ⟶ X) (r : Z ⟶ X) (w : q ≫ p = r)
    (M : X.Modules) (s : Γ((pullback p).obj M, ⊤)) : Γ((pullback r).obj M, ⊤) :=
  (tri q p r w M).hom.app ⊤ (pullbackSection q s)

lemma step_comp (a : W ⟶ Z) (b : Z ⟶ Y) (p : Y ⟶ X)
    (q : Z ⟶ X) (c : W ⟶ Y) (r : W ⟶ X)
    (hb : b ≫ p = q) (ha : a ≫ b = c) (h : a ≫ q = r) (k : c ≫ p = r)
    (M : X.Modules) (s : Γ((pullback p).obj M, ⊤)) :
    stepSec a q r h M (stepSec b p q hb M s) = stepSec c p r k M s := by
  subst c
  unfold stepSec
  refine (congrArg ((tri a q r h M).hom.app ⊤) (pullbackSection_map a (tri b p q hb M).hom ⊤ (pullbackSection b s)).symm).trans ?_
  refine (congrArg (fun z => z.app ⊤ (pullbackSection a (pullbackSection b s)))
    (tri_assoc a b p q _ r hb rfl h k M)).trans ?_
  exact congrArg ((tri _ _ _ k M).hom.app ⊤) (pullbackSection_comp_hom a b ⊤ s)


lemma flatten_step (a : W ⟶ Z) (b : Z ⟶ Y) (p : Y ⟶ X)
    (c : W ⟶ Y) (ha : a ≫ b = c) (M : X.Modules)
    (s : Γ((pullback b).obj ((pullback p).obj M), ⊤)) :
    ((pullbackComp c p).hom.app M).app ⊤ (stepSec a b c ha _ s) =
    stepSec a (b ≫ p) (c ≫ p) (by rw [← Category.assoc, ha]) M
      (((pullbackComp b p).hom.app M).app ⊤ s) := by
  have w : a ≫ b ≫ p = c ≫ p := by rw [← Category.assoc, ha]
  have h := tri_assoc a b p (b ≫ p) c (c ≫ p) rfl ha w rfl M
  have t := pullbackSection_map a (tri b p (b ≫ p) rfl M).hom ⊤ s
  have e := congrArg ((tri a (b ≫ p) (c ≫ p) w M).hom.app ⊤) t
  exact (congrArg (fun z => z.app ⊤ (pullbackSection a s)) h.symm).trans e

lemma step_smul (q : Z ⟶ Y) (p : Y ⟶ X) (r : Z ⟶ X) (w : q ≫ p = r)
    (M : X.Modules) (s : Γ((pullback p).obj M, ⊤)) (x : Γ(Y, ⊤)) :
    stepSec q p r w M (x • s) = q.appTop x • stepSec q p r w M s := by
  exact (congrArg ((tri q p r w M).hom.app ⊤)
    (((pullbackPushforwardAdjunction q).unit.app ((pullback p).obj M)).app_smul x s)).trans
    ((tri q p r w M).hom.app_smul (q.appTop x) (pullbackSection q s))

lemma square_step (f : X ⟶ Y) {U V : Y.Etale} (g : V ⟶ U)
    (M : Y.Modules) (s : Γ((pullback U.hom).obj M, ⊤)) :
    let u := (change f).obj U
    let v := (change f).obj V
    let t := (change f).map g
    stepSec t.left (u.hom ≫ f) (v.hom ≫ f) (by rw [← Category.assoc, show t.left ≫ u.hom = v.hom from t.w]) M
      (stepSec (Limits.pullback.fst U.hom f) U.hom (u.hom ≫ f) Limits.pullback.condition M s) =
    stepSec (Limits.pullback.fst V.hom f) V.hom (v.hom ≫ f) Limits.pullback.condition M
      (transport M g s) := by
  let t := (change f).map g
  have comm : t.left ≫ Limits.pullback.fst U.hom f = Limits.pullback.fst V.hom f ≫ g.left := by
    simp [t, change]
  let c := Limits.pullback.fst V.hom f ≫ g.left
  have k : c ≫ U.hom = ((change f).obj V).hom ≫ f := by
    rw [show c = Limits.pullback.fst V.hom f ≫ g.left from rfl, Category.assoc, show g.left ≫ U.hom = V.hom from g.w]
    exact Limits.pullback.condition
  exact (step_comp t.left (Limits.pullback.fst U.hom f) U.hom (((change f).obj U).hom ≫ f) c _ Limits.pullback.condition comm (by rw [← Category.assoc, show t.left ≫ ((change f).obj U).hom = ((change f).obj V).hom from t.w]) k M s).trans
    (step_comp (Limits.pullback.fst V.hom f) g.left U.hom V.hom c _ g.w rfl Limits.pullback.condition k M s).symm

lemma bases_pull (f : X ⟶ Y) {L : LineBundle Y}
    {h : IsLineBundle ((pullback f).obj L.val)}
    {P : Torsor (Gm d Y)} {Q : Torsor (Gm d X)}
    (hp : Bases P L) (hq : Bases Q ⟨_, h⟩) : Pulls f P Q := by
  obtain ⟨a, na, aa⟩ := hp
  obtain ⟨b, nb, ab⟩ := hq
  let u := (change f).obj
  let j (V : X.Etale) := (pullbackComp V.hom f).app L.val
  let flat (V : X.Etale) (x : Pts Q V) := (j V).hom.app ⊤ (value (b V x))
  have inj (V : X.Etale) : Function.Injective (flat V) := by
    intro x y he
    apply (b V).injective
    apply frame_ext
    have t := congrArg ((j V).inv.app ⊤) he
    unfold flat at t
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Hom.comp_app, Iso.hom_inv_id, Hom.id_app, ConcreteCategory.id_apply,
      ConcreteCategory.id_apply] at t
  let m (U : Y.Etale) (x : Pts P U) :=
    (b (u U)).symm (pullFrame (Limits.pullback.fst U.hom f) (a U x) ≪≫
      tri _ U.hom ((u U).hom ≫ f) Limits.pullback.condition L.val ≪≫ (j (u U)).symm)
  have hm (U : Y.Etale) (x : Pts P U) :
      flat (u U) (m U x) = stepSec (Limits.pullback.fst U.hom f) U.hom
        ((u U).hom ≫ f) Limits.pullback.condition L.val (value (a U x)) := by
    unfold flat m
    rw [Equiv.apply_symm_apply]
    let e := tri (Limits.pullback.fst U.hom f) U.hom ((u U).hom ≫ f) Limits.pullback.condition L.val
    change (j (u U)).hom.app ⊤ ((j (u U)).inv.app ⊤
      (e.hom.app ⊤ (value (pullFrame _ (a U x))))) = _
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.inv_hom_id, Hom.id_app,
      ConcreteCategory.id_apply, value_pullFrame]
    rfl
  refine ⟨m, ?_, ?_⟩
  · intro U V g x
    let t := (change f).map g
    apply inj
    rw [hm, na]
    refine Eq.trans ?_ (square_step f g L.val (value (a U x)))
    rw [← hm]
    unfold flat
    rw [nb]
    exact flatten_step t.left (u U).hom f (u V).hom t.w L.val _
  · intro U r x
    apply inj
    rw [hm, aa, step_smul]
    unfold flat
    rw [ab, Hom.app_smul]
    exact congrArg (fun z => (Limits.pullback.fst U.hom f).appTop r.toMul.val.val • z)
      (hm U x).symm
end Triangles
end FrameCalculus


section
open Scheme.Modules
variable {X : Scheme.{u}} (M : X.Modules)

abbrev Frames (U : X.Etale) := Frame ((pullback U.hom).obj M)

def restrictBasis {U V : X.Etale} (g : V ⟶ U) (x : Frames M U) : Frames M V :=
  pullFrame g.left x ≪≫ tri _ _ _ g.w M

lemma value_restrictBasis {U V : X.Etale} (g : V ⟶ U) (x : Frames M U) :
    value (restrictBasis M g x) = stepSec g.left U.hom V.hom g.w M (value x) :=
  congrArg ((tri g.left U.hom V.hom g.w M).hom.app ⊤) (value_pullFrame g.left x)

lemma restrictBasis_comp {U V W : X.Etale} (f : W ⟶ V) (g : V ⟶ U) (x : Frames M U) :
    restrictBasis M f (restrictBasis M g x) = restrictBasis M (f ≫ g) x := by
  apply frame_ext
  rw [value_restrictBasis, value_restrictBasis, value_restrictBasis]
  exact step_comp f.left g.left U.hom V.hom (f ≫ g).left W.hom g.w rfl f.w (f ≫ g).w M _

lemma restrictBasis_id (U : X.Etale) (x : Frames M U) : restrictBasis M (𝟙 U) x = x := by
  have inj : Function.Injective (restrictBasis M (𝟙 U)) := by
    intro a b h
    let j := tri (𝟙 U.left) U.hom U.hom (Category.id_comp _) M
    have he := congrArg Iso.hom h
    change ((SchemeFoundations.LineBundles.pullbackUnitIso (𝟙 U.left)).inv ≫
      (pullback (𝟙 U.left)).map a.hom) ≫ j.hom =
      ((SchemeFoundations.LineBundles.pullbackUnitIso (𝟙 U.left)).inv ≫
      (pullback (𝟙 U.left)).map b.hom) ≫ j.hom at he
    rw [cancel_mono, cancel_epi] at he
    apply Iso.ext
    let n := (pullbackId U.left).hom
    have hn : IsIso (n.app (unit U.left)) := inferInstanceAs (IsIso ((pullbackId U.left).hom.app _))
    apply (cancel_epi (n.app (unit U.left))).mp
    exact (n.naturality a.hom).symm.trans ((congrArg (fun z => z ≫ n.app _) he).trans
      (n.naturality b.hom))
  apply inj
  rw [restrictBasis_comp, Category.id_comp]

def framePresheaf : X.Etaleᵒᵖ ⥤ Type u where
  obj U := Frames M U.unop
  map g := ↾(restrictBasis M g.unop)
  map_id U := by apply ConcreteCategory.hom_ext; intro x; exact restrictBasis_id M U.unop x
  map_comp f g := by apply ConcreteCategory.hom_ext; intro x; exact (restrictBasis_comp M g.unop f.unop x).symm

lemma restrictBasis_scale {U V : X.Etale} (g : V ⟶ U) (r : Roots 0 U.left) (x : Frames M U) :
    restrictBasis M g (scale r x) = scale (resRoot 0 g.left r) (restrictBasis M g x) := by
  apply frame_ext
  rw [value_restrictBasis, value_scale, value_scale, value_restrictBasis, step_smul]
  rfl

end

section
open Scheme.Modules
variable {X : Scheme.{u}} (L : LineBundle X)

lemma localFrames (U : X.Etale) :
    ∃ (V : U.left → X.Etale) (g : ∀ i, V i ⟶ U),
      Sieve.ofArrows V g ∈ X.smallEtaleTopology U ∧ ∀ i, Nonempty (Frames L.val (V i)) := by
  choose W hw e using SchemeFoundations.LineBundles.pullbackIsLineBundle U.hom L.val L.2
  let V (x : U.left) := Scheme.Etale.mk ((W x).ι ≫ U.hom)
  refine ⟨V, fun x => MorphismProperty.Over.homMk (W x).ι rfl trivial, ?_, ?_⟩
  · apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
    exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,⟨x,hw x⟩,rfl⟩
  · intro x
    exact ⟨(Classical.choice (e x)).symm ≪≫
      (restrictFunctorIsoPullback (W x).ι).app _ ≪≫ (pullbackComp (W x).ι U.hom).app L.val⟩

def frameTorsor (d : rootsDescent.{u})
    (hs : Presheaf.IsSheaf X.smallEtaleTopology (framePresheaf L.val)) : Torsor (Gm d X) where
  carrier := ⟨framePresheaf L.val, hs⟩
  localSections U := by
    obtain ⟨V,g,hg,he⟩ := localFrames L U
    refine X.smallEtaleTopology.superset_covering ?_ hg
    rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact he
  act {U} r x := scale (show Roots 0 U.left from r) x
  zero {U} x := by
    apply frame_ext
    rw [value_scale]
    exact one_smul _ _
  add {U} a b x := by
    apply frame_ext
    rw [value_scale, value_scale, value_scale]
    exact mul_smul (show Roots 0 U.left from a).toMul.val.val
      (show Roots 0 U.left from b).toMul.val.val (value x)
  restrict {U V} f a x := restrictBasis_scale L.val f a x
  principal x := principal x

lemma frameTorsor_bases (d : rootsDescent.{u})
    (hs : Presheaf.IsSheaf X.smallEtaleTopology (framePresheaf L.val)) :
    Bases (frameTorsor L d hs) L :=
  ⟨fun _ => Equiv.refl _, fun f x => value_restrictBasis L.val f x,
    fun _ a x => value_scale a x⟩
end

section Lifts
variable {X Y : Scheme.{u}} {d : rootsDescent.{u}}
lemma trivializing_cover {A : AbSheaf X} (T : Torsor A) :
    ∃ V : (topObj X).left → Over (topObj X), Cech.Covers V ∧
      Nonempty (∀ i, Pts T (V i).left) := by
  let S : X.smallEtaleTopology.Cover (topObj X) := ⟨_, T.localSections _⟩
  obtain ⟨ι, U, f, he⟩ := S.1.exists_eq_ofArrows
  have h := S.2
  rw [he, Scheme.ofArrows_mem_smallEtaleTopology_iff] at h
  have cov (x : (topObj X).left) : ∃ i, x ∈ Set.range (f i).left :=
    Set.mem_iUnion.mp (h.symm ▸ Set.mem_univ x : x ∈ ⋃ i, Set.range (f i).left)
  choose i hi using cov
  refine ⟨fun x => Over.mk (f (i x)), ?_, ⟨fun x => Classical.choice
    (show S.1 (f (i x)) by rw [he]; exact Sieve.ofArrows_mk _ _ _)⟩⟩
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, hi x⟩

open EtaTorsorCoh in
lemma signed_lift {A : AbSheaf X} (T : Torsor A) (a : H1 A)
    (ha : ∀ {ι : Type u} (V : ι → Over (topObj X)), Cech.Covers V →
      ∀ t h, CechImage (M := A) V (difference T V t) h ↔ h = a) :
    Realizes T (-a) := by
  let I := InjectiveResolution.of A
  obtain ⟨h,z,hz,⟨L⟩⟩ := has_affine I T
  have r := transport_lift I T hz L (fun J => makeComparison I J (𝟙 A))
  obtain ⟨V,hV,⟨t⟩⟩ := trivializing_cover T
  have eq := (ha V hV t (-h)).mp ((cech_iff r hV t).mpr rfl)
  rwa [← eq, neg_neg]

section Cohomology
open EtaTorsorCoh
variable {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
    (f : X ⟶ Y) (hf : IsIso (Derived.comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))
    (I : InjectiveResolution (Gm d Y)) (J : InjectiveResolution (Gm d X))

lemma pull_class (F : PullComparison s f hf I J)
    {P : Torsor (Gm d Y)} {Q : Torsor (Gm d X)}
    {a : H1 (Gm d Y)} {b : H1 (Gm d X)}
    (ha : Realizes P (-a)) (hb : Realizes Q (-b)) (pq : Pulls f P Q) :
    Slice.pullCohomology s f hf (rootsPull (c := c) d s.adj f 0) 1 a = b := by
  obtain ⟨u,hu,⟨B⟩⟩ := ha I
  obtain ⟨w,hw,⟨D⟩⟩ := hb J
  obtain ⟨e,ne,ae⟩ := pq
  let A := J.cochainComplex.X 0
  let R := J.cochainComplex.X 1
  let m := J.cochainComplex.d 0 1
  let H := direct AddCommGrpCat c f
  let G (U : Y.Etale) (x : Pts P U) : Sec A ((change f).obj U) := F.g.hom.app (op U) (B.val U x)
  let t (U : Y.Etale) (x : Pts P U) := G U x - D.val _ (e U x)
  have nt {U W : Y.Etale} (l : W ⟶ U) (x : Pts P U) :
      (H.obj A).obj.map l.op (t U x) = t W (res P l x) := by
    unfold t G
    rw [map_sub, ← ConcreteCategory.comp_apply, ← F.g.hom.naturality, ConcreteCategory.comp_apply,
      B.natural]
    exact congrArg (fun y => G W (res P l x) - y)
      ((D.natural ((change f).map l) (e U x)).trans (congrArg (D.val _) (ne l x)))
  have ti (U : Y.Etale) (k : Sec (Gm d Y) U) (x : Pts P U) : t U (P.act k x) = t U x := by
    have eq : G U (P.act k x) = (Torsors.inc J).hom.app (op ((change f).obj U))
        (resRoot 0 (Limits.pullback.fst U.hom f) k) + G U x := by
      unfold G
      rw [B.equivariant,map_add]
      exact congrArg (fun q : Gm d Y ⟶ H.obj A => (show Sec A ((change f).obj U) from q.hom.app (op U) k) + G U x) F.aug
    unfold t
    rw [eq, ae, D.equivariant, add_sub_add_left_eq_sub]
  obtain ⟨v,hv⟩ := invariant_descends P (H.obj A) t nt ti
  let i := Slice.overIdentity f
  let z : Sec R ((change f).obj (topObj Y)) := F.r.hom.app (op (topObj Y)) u
  have bd : m.hom.app _ v = z - R.obj.map i.hom.op w := by
    apply (el (Sec (H.obj R) (topObj Y))).symm.injective
    apply (H.obj R).property.hom_ext ⟨_,P.localSections _⟩
    rintro ⟨U,l,⟨x⟩⟩
    apply (el _).injective
    rw [el_comp, el_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have eg : m.hom.app _ (G U x) = (H.obj R).obj.map l.op z := by
      refine (congrArg (fun q => q.hom.app (op U) (B.val U x)) F.comm).trans ?_
      change F.r.hom.app (op U) ((I.cochainComplex.d 0 1).hom.app (op U) (B.val U x)) = _
      rw [B.boundary U l, ← ConcreteCategory.comp_apply, F.r.hom.naturality]
      rfl
    change (H.obj R).obj.map l.op ((H.map m).hom.app _ v) = _
    rw [← ConcreteCategory.comp_apply, ← (H.map m).hom.naturality,
      ConcreteCategory.comp_apply, hv U l x]
    conv_rhs => rw [map_sub]
    change m.hom.app _ (G U x - D.val _ (e U x)) =
      R.obj.map ((change f).map l).op z - R.obj.map ((change f).map l).op (R.obj.map i.hom.op w)
    rw [map_sub, eg, D.boundary _ ((change f).map l ≫ i.hom), op_comp,
      R.obj.map_comp, ConcreteCategory.comp_apply]
    rfl
  apply neg_injective
  rw [← map_neg]
  apply sub_eq_zero.mp
  apply represents_unique J (represents_sub J (F.classes u _ hu) hw)
  apply (represents_zero J _).mpr
  refine ⟨A.obj.map i.inv.op v, ?_⟩
  change m.hom.app _ (A.obj.map i.inv.op v) = R.obj.map i.inv.op z - (show Sec R (topObj X) from w)
  rw [← ConcreteCategory.comp_apply, m.hom.naturality, ConcreteCategory.comp_apply]
  refine (congrArg (R.obj.map i.inv.op) bd).trans ?_
  rw [map_sub, ← ConcreteCategory.comp_apply, ← R.obj.map_comp, ← op_comp,
    Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

end Cohomology
end Lifts

section
variable {X : Scheme.{u}} {d : rootsDescent.{u}}

lemma trivial_of_point {P : Torsor (Gm d X)} {L : LineBundle X}
    (p : Bases P L) (x : Pts P (topObj X)) : picClass L = 1 := by
  obtain ⟨b, _⟩ := p
  let j : unit X ≅ L.val := b (topObj X) x ≪≫ (Scheme.Modules.pullbackId X).app L.val
  exact Quotient.sound (s := lineBundleIso X)
    (a := L) (b := SchemeFoundations.LineBundles.trivialLineBundle X) ⟨j.symm⟩

lemma pic_injective (a : Pic X → H1 (Gm d X))
    (mul : ∀ L K : LineBundle X,
      a (picClass (SchemeFoundations.LineBundles.tensorLineBundle L K)) =
        a (picClass L) + a (picClass K))
    (zero : ∀ L, a (picClass L) = 0 → picClass L = 1) :
    Function.Injective a := by
  have h (x y : Pic X) : a (x * y) = a x + a y := by
    refine Quotient.inductionOn₂ x y ?_
    intro L K
    exact mul L K
  have h1 : a 1 = 0 := by
    have t := h 1 1
    rw [one_mul] at t
    exact add_left_cancel ((add_zero _).trans t).symm
  have hz (x : Pic X) : a x = 0 → x = 1 := Quotient.inductionOn x zero
  intro x y he
  apply mul_inv_eq_one.mp
  apply hz
  rw [h, he, ← h, mul_inv_cancel, h1]
end

section
variable {X : Scheme.{u}} {d : rootsDescent.{u}}
  {ι : Type u} {V : ι → Over (topObj X)} (P : Torsor (Gm d X))
  (s : ∀ i, Pts P (V i).left) (L : LineBundle X)
  (t : ∀ i, Frames L.val (V i).left)

def Matches : Prop :=
  ∀ i j (W : X.Etale) (f : W ⟶ (V i).left) (g : W ⟶ (V j).left),
    scale (difference P V s i j W f g) (restrictBasis L.val f (t i)) =
      restrictBasis L.val g (t j)

lemma sameDifferences (hs : Presheaf.IsSheaf X.smallEtaleTopology (framePresheaf L.val))
    (ht : Matches P s L t) :
    difference P V s = difference (frameTorsor L d hs) V t := by
  funext i j W f g
  let Q := frameTorsor L d hs
  let e := Equiv.ofBijective _ (Q.principal (res Q f (t i)))
  exact (e.eq_symm_apply).mpr (ht i j W f g)

lemma equivalentOfMatch (hc : Classification X)
    (hs : Presheaf.IsSheaf X.smallEtaleTopology (framePresheaf L.val))
    (hV : Cech.Covers V) (ht : Matches P s L t) :
    Equivalent P (frameTorsor L d hs) := by
  obtain ⟨cl,_,eq,_,_,_,cc⟩ := hc
  apply (eq _ _ _).mp
  let Q := frameTorsor L d hs
  have h := (cc _ Q V hV t (cl _ Q)).mpr rfl
  rw [← sameDifferences P s L t hs ht] at h
  exact ((cc _ P V hV s _).mp h).symm
end

/-- Reduction to geometric descent and operations on frames. -/
theorem comparison_of_bases
    (sheaf : ∀ (_ : rootsDescent.{u}) (X : Scheme.{u}) (L : LineBundle X),
      Presheaf.IsSheaf X.smallEtaleTopology (framePresheaf L.val))
    (descend : ∀ {d : rootsDescent.{u}} {X : Scheme.{u}} (P : Torsor (Gm d X))
      {ι : Type u} (V : ι → Over (topObj X)), Cech.Covers V →
      ∀ s : ∀ i, Pts P (V i).left, ∃ (L : LineBundle X) (t : ∀ i, Frames L.val (V i).left),
        Matches P s L t) :
    Specs.GeoVolumeTwo.EtaPic.comparison.{u} := by
  have natural : ∀ {d : rootsDescent.{u}} {c : continuousChange.{u}}
      (s : Derived.System AddCommGrpCat.{u} c) {X Y : Scheme.{u}} (f : X ⟶ Y)
      (hf : IsIso (Derived.comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))
      {P : Torsor (Gm d Y)} {Q : Torsor (Gm d X)}
      {a : H1 (Gm d Y)} {b : H1 (Gm d X)},
      EtaTorsorCoh.Realizes P (-a) → EtaTorsorCoh.Realizes Q (-b) →
      Pulls f P Q → Slice.pullCohomology s f hf (rootsPull (c := c) d s.adj f 0) 1 a = b := by
    intro d c s X Y f hf P Q a b ha hb pq
    let I := InjectiveResolution.of (Gm d Y)
    let J := InjectiveResolution.of (Gm d X)
    obtain ⟨F⟩ := resolutionComparison s f hf I J
    exact pull_class s f hf I J F ha hb pq
  intro d
  choose c sc eqc zc ic ac cc using EtaTorsorCoh.classification.{u}
  let B (X : Scheme.{u}) (L : LineBundle X) := frameTorsor L d (sheaf d X L)
  have hb (X : Scheme.{u}) (L : LineBundle X) : Bases (B X L) L :=
    frameTorsor_bases L d (sheaf d X L)
  let cl (X : Scheme.{u}) := c X (Gm d X)
  let a (X : Scheme.{u}) : Pic X → H1 (Gm d X) :=
    Quotient.lift (s := lineBundleIso X) (fun L => cl X (B X L)) (by
      intro L K h
      obtain ⟨i⟩ := h
      exact (eqc X _ _ _).mpr (bases_equivalent (bases_iso (K := K) (hb X L) i) (hb X K)))
  have crit (X : Scheme.{u}) (P : Torsor (Gm d X)) (L : LineBundle X) :
      Bases P L ↔ cl X P = a X (picClass L) :=
    ⟨fun p => (eqc X _ _ _).mpr (bases_equivalent p (hb X L)),
      fun h => bases_precomp ((eqc X _ P (B X L)).mp h) (hb X L)⟩
  have bij (X : Scheme.{u}) : Function.Bijective (a X) := by
    constructor
    · apply pic_injective (d := d)
      · intro L K
        let T := SchemeFoundations.LineBundles.tensorLineBundle L K
        exact ((ac X _ _ _ _).mp (bases_product (L := L) (K := K) (h := T.property) (hb X L) (hb X K)
          (hb X T))).symm
      · intro L h
        obtain ⟨x⟩ := (zc X _ (B X L)).mp h
        exact trivial_of_point (hb X L) x
    · intro x
      obtain ⟨P, rfl⟩ := sc X (Gm d X) x
      obtain ⟨V,hV,⟨s⟩⟩ := trivializing_cover P
      obtain ⟨L,t,ht⟩ := descend P V hV s
      have e := equivalentOfMatch P s L t (EtaTorsorCoh.classification X) (sheaf d X L) hV ht
      exact ⟨picClass L, ((eqc X _ _ _).mpr e).symm⟩
  refine ⟨fun X => Equiv.ofBijective (a X) (bij X), cl, fun X => sc X _, crit,
    fun X P _ V hV => cc X _ P V hV, ?_, ?_, ?_⟩
  · intro X L K h
    exact ((ac X _ _ _ _).mp (bases_product (hb X L) (hb X K) (hb X ⟨_,h⟩))).symm
  · intro c s X Y f hf L h
    exact natural (c := c) s f hf (P := B Y L) (Q := B X ⟨_, h⟩)
      (signed_lift _ _ (fun V => cc Y _ _ V)) (signed_lift _ _ (fun V => cc X _ _ V))
      (bases_pull f (h := h) (hb Y L) (hb X ⟨_, h⟩))
  · intro X Y f L h P Q hp
    constructor
    · intro pq
      let c₀ : continuousChange.{u} := EtaImages.continuity.{u}.1
      obtain ⟨s⟩ := (EtaDerived.systems.2.2.2 c₀).1
      obtain ⟨hc, _⟩ := (EtaSlice.groups c₀ s).2.1 1
      have eq := natural (c := c₀) s f (hc f) (P := P) (Q := Q) (a := cl Y P) (b := cl X Q)
        (signed_lift _ _ (fun V => cc Y _ _ V)) (signed_lift _ _ (fun V => cc X _ _ V)) pq
      rw [← eq, hp]
      exact natural (c := c₀) s f (hc f) (P := B Y L) (Q := B X ⟨_, h⟩)
        (signed_lift _ _ (fun V => cc Y _ _ V)) (signed_lift _ _ (fun V => cc X _ _ V))
        (bases_pull f (h := h) (hb Y L) (hb X ⟨_, h⟩))
    · intro hq
      exact bases_pull f (h := h) ((crit Y P L).mpr hp) ((crit X Q ⟨_,h⟩).mpr hq)

/-- Étale Picard comparison via the torsor of bases of a line bundle. -/
theorem comparison : Specs.GeoVolumeTwo.EtaPic.comparison.{u} := by
  apply comparison_of_bases
  · intro d X L
    apply EtaPicFrameSheaf.descent d X L (framePresheaf L.val) (fun _ => Equiv.refl _)
    intro W U f x
    exact value_restrictBasis L.val f x
  · intro d X P ι V hV s
    obtain ⟨L, t, ht⟩ := EtaPicTransitionDescent.transition d X P V hV s
    refine ⟨L, t, ?_⟩
    intro i j W f g
    apply frame_ext
    rw [value_scale, value_restrictBasis, value_restrictBasis]
    exact ht i j W f g

end GeoVolumeTwo.EtaPic
