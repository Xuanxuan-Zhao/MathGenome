import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSlice
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPullRestriction

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice DerivedCategory.Plus Opposite
open CategoryTheory.Functor
universe u
noncomputable section
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.EtaPullRestriction

section
variable {B C D : Type*} [Category* B] [Category* C] [Category* D]
  [Abelian B] [Abelian C] [Abelian D] [EnoughInjectives B] [EnoughInjectives C]
  {L : B ⥤ C} {R : C ⥤ B} [L.Additive] [R.Additive]
  {G E : B ⥤ D} {I : C ⥤ D} [G.Additive] [E.Additive] [I.Additive]

/-- Transport an ordinary restriction square through the derived adjunction. -/
lemma deriveUnitSquare (a : L ⊣ R) (b : derive L ⊣ derive R) (hc : compatible a b)
    (d : R ⋙ G ≅ I) (e : L ⋙ I ≅ E) (t : G ⟶ E)
    (h : ∀ X, G.map (a.unit.app X) =
      t.app X ≫ e.inv.app X ≫ d.inv.app (L.obj X)) (X : DerivedCategory.Plus B) :
    (derive G).map (b.unit.app X) =
      t.rightDerivedFunctorPlus.app X ≫ (comparison e).app X ≫
        (comparison d).app ((derive L).obj X) := by
  suffices (Functor.leftUnitor (derive G)).inv ≫ whiskerRight b.unit (derive G) ≫
      (Functor.associator _ _ _).hom =
      t.rightDerivedFunctorPlus ≫ comparison e ≫ whiskerLeft (derive L) (comparison d) by
    simpa only [NatTrans.comp_app, leftUnitor_inv_app, whiskerRight_app, associator_hom_app,
      Category.id_comp, Category.comp_id, whiskerLeft_app] using NatTrans.congr_app this X
  apply Functor.rightDerived_ext _ G.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso B)
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, leftUnitor_inv_app, associator_hom_app, Category.id_comp, Category.comp_id,
    EtaDerived.comparison_app_assoc, NatTrans.rightDerivedFunctorPlus_fac_app_assoc]
  rw [← EtaSlice.unitLaw a b hc K]
  simp only [Functor.map_comp]
  have hn := G.rightDerivedFunctorPlusUnit.naturality (a.unit.mapCochainComplexPlus.app K)
  have hd := (comparison d).naturality (L.rightDerivedFunctorPlusUnit.app K)
  simp only [Functor.comp_map, Functor.comp_obj] at hn hd
  change _ = G.rightDerivedFunctorPlusUnit.app K ≫ (derive G).map (Q.map (a.unit.mapCochainComplexPlus.app K)) at hn
  rw [← reassoc_of% hn, hd, EtaDerived.comparison_app_assoc]
  simp only [← Functor.map_comp_assoc]
  have hh : G.mapCochainComplexPlus.map (a.unit.mapCochainComplexPlus.app K) =
      t.mapCochainComplexPlus.app K ≫ e.inv.mapCochainComplexPlus.app K ≫
        d.inv.mapCochainComplexPlus.app (L.mapCochainComplexPlus.obj K) := by
    ext n
    exact h (K.obj.X n)
  rw [hh]
  rfl

omit [Abelian B] [Abelian C] [Abelian D] [EnoughInjectives B] [EnoughInjectives C] in
lemma finishUnitSquare {R : C ⥤ B} {G : B ⥤ D} {I : C ⥤ D}
    (d : I ⟶ R ⋙ G) {M' : D} {X : B} {P Q : C}
    (v : G.obj X ⟶ M') (w : M' ⟶ I.obj P)
    (r : X ⟶ R.obj P) (p : P ⟶ Q)
    (h : G.map r = v ≫ w ≫ d.app P) [IsIso (d.app Q)] :
    v ≫ (w ≫ I.map p) = G.map (r ≫ R.map p) ≫ inv (d.app Q) := by
  rw [IsIso.eq_comp_inv, Category.assoc, Category.assoc, d.naturality, Functor.comp_map,
    G.map_comp, h, Category.assoc, Category.assoc]
end

open Low
variable (c : continuousChange.{u}) (s : Derived.System AddCommGrpCat.{u} c)
  {X : Scheme.{u}} (V : X.Etale)

lemma diagonal :
    EtaSlice.diagObj V ≫ (change V.hom).map (toIdentity V) =
      (overIdentity V.hom).inv := by
  apply (Scheme.Etale.forget V.left ⋙ Over.forget V.left).map_injective
  change (EtaSlice.diagObj V).left ≫ ((change V.hom).map (toIdentity V)).left =
    (overIdentity V.hom).inv.left
  apply (cancel_mono (pullback.snd (𝟙 X) V.hom)).mp
  simp [change, EtaSlice.diagObj, overIdentity, identityObject]

lemma ordinary (F : AbSheaf X) :
    (Derived.sections AddCommGrpCat.{u} X).map ((s.adj V.hom).unit.app F) =
      (restrict V).app F ≫ (EtaSlice.evalBase _ c s V).hom.app F ≫
        (sectionsIso _ c V.hom).inv.app ((inverseImage _ V.hom).obj F) := by
  rw [← Category.assoc]
  apply (Iso.eq_comp_inv _).mpr
  let N := (inverseImage AddCommGrpCat.{u} V.hom).obj F
  change ((s.adj V.hom).unit.app F).hom.app _ ≫ N.obj.map (overIdentity V.hom).inv.op =
    F.obj.map (toIdentity V).op ≫ ((s.adj V.hom).unit.app F).hom.app _ ≫
      N.obj.map (EtaSlice.diagObj V).op
  erw [← Category.assoc, ((s.adj V.hom).unit.app F).hom.naturality (toIdentity V).op, Category.assoc]
  change _ = _ ≫ N.obj.map ((change V.hom).map (toIdentity V)).op ≫ _
  rw [← map_comp, ← op_comp, diagonal]
  rfl

theorem restriction : Specs.GeoVolumeTwo.EtaPullRestriction.restriction.{u} := by
  intro c s X V hf F N a ha n
  let := s.add V.hom
  let d := sectionsIso AddCommGrpCat.{u} c V.hom
  let e := (EtaSlice.evalBase _ c s V).symm
  let p := (Low.pullOne s V.hom F) ≪≫ (singleFunctor _ 0).mapIso (asIso a)
  let i := (EtaSlice.evalDerived _ c s EtaImages.groups.2 V).app F ≪≫
    (RGamma AddCommGrpCat.{u} V.left).mapIso ((singleFunctor _ 0).mapIso (asIso a))
  refine ⟨(homologyFunctor _ n).mapIso i, ?_⟩
  have h := deriveUnitSquare (s.adj V.hom) (s.derivedAdj V.hom) (s.law V.hom)
    d e (restrict V) (ordinary c s V) (one F)
  have k := finishUnitSquare (comparison d) _ _ _ p.hom h
  unfold pullCohomology
  rw [Adjunction.homEquiv_unit]
  change _ ≫ (homologyFunctor AddCommGrpCat.{u} n).map
    (((comparison e).app (one F) ≫ (RGamma AddCommGrpCat.{u} V.left).map
      (Low.pullOne s V.hom F).hom) ≫ (RGamma AddCommGrpCat.{u} V.left).map
        ((singleFunctor _ 0).map a)) = _
  rw [Category.assoc, ← map_comp, ← map_comp]
  exact congrArg (fun z => (homologyFunctor AddCommGrpCat.{u} n).map z) k

end GeoVolumeTwo.EtaPullRestriction
