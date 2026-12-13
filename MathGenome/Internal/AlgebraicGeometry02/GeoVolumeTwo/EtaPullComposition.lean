import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPullComposition
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPic

open CategoryTheory AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open DerivedCategory.Plus GeoVolumeTwo.EtaPic GeoVolumeTwo.Etale.Derived.Low
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace GeoVolumeTwo.EtaPullComposition
section
variable {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
  [Abelian C] [Abelian D] [Abelian E] [Abelian B]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
  {F : C ⥤ D} {G : D ⥤ E} {J : C ⥤ E} [F.Additive] [G.Additive] [J.Additive]
  {H : E ⥤ B} {I : D ⥤ B} {T : C ⥤ B}
  [H.Additive] [I.Additive] [T.Additive]

/-- Composition on derived sections follows by cancelling the two comparison isomorphisms. -/
lemma sectionMap_comp (e : F ⋙ G ≅ J) (d : G ⋙ H ≅ I) (b : J ⋙ H ≅ T) (a : F ⋙ I ≅ T)
    [IsIso (comparison d)] [IsIso (comparison b)] [IsIso (comparison a)]
    (h : ∀ X, b.inv.app X ≫ H.map (e.inv.app X) =
      a.inv.app X ≫ d.inv.app (F.obj X))
    {K : CochainComplex.Plus C} {M : CochainComplex.Plus D} {L : CochainComplex.Plus E}
    (v : L ⟶ G.mapCochainComplexPlus.obj M)
    (u : M ⟶ F.mapCochainComplexPlus.obj K)
    (t : L ⟶ J.mapCochainComplexPlus.obj K)
    (ht : t ≫ e.inv.mapCochainComplexPlus.app K = v ≫ G.mapCochainComplexPlus.map u) :
    derivedSectionMap d v ≫ derivedSectionMap a u = derivedSectionMap b t := by
  let x := Q.map u ≫ F.rightDerivedFunctorPlusUnit.app K
  have hn : (derive I).map x ≫ (comparison d).app ((derive F).obj (Q.obj K)) =
      (comparison d).app (Q.obj M) ≫ (derive H).map ((derive G).map x) :=
    (comparison d).naturality x
  dsimp only [x] at hn
  apply (cancel_mono ((comparison a).app (Q.obj K))).mp
  apply (cancel_mono ((comparison d).app ((derive F).obj (Q.obj K)))).mp
  unfold derivedSectionMap
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [← EtaDerived.comparison_assoc e d b a h, IsIso.inv_hom_id_assoc,
    hn, IsIso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (derive H).map
  rw [Category.assoc, Category.assoc, EtaDerived.comparison_app, ← Q.map_comp_assoc, ht,
    Q.map_comp, Category.assoc, Functor.map_comp, ← Category.assoc (Q.map (G.mapCochainComplexPlus.map u))]
  have hu := G.rightDerivedFunctorPlusUnit.naturality u
  simp only [Functor.comp_map] at hu
  rw [hu, Category.assoc]
end

section
variable {C D E : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D] [Category.{u+1} E]
    [Abelian C] [Abelian D] [Abelian E]
    {F : C ⥤ D} {G : D ⥤ E} {J : C ⥤ E} [F.Additive] [G.Additive] [J.Additive]
    {P : D ⥤ C} {R : E ⥤ D} {S : E ⥤ C} [P.Additive] [R.Additive] [S.Additive]

/-- Maps from a complex concentrated in degree zero agree if they agree in degree zero. -/
lemma adjArrow_comp (e : F ⋙ G ≅ J) (p : P ⊣ F) (q : R ⊣ G) (a : S ⊣ J)
    {L : E} {M : D} {N : C} (v : L ⟶ G.obj M) (u : M ⟶ F.obj N) :
    adjArrow a ((a.homEquiv _ _).symm (v ≫ G.map u ≫ e.hom.app N)) ≫
        e.inv.mapCochainComplexPlus.app (stalkComplex N) =
    adjArrow q ((q.homEquiv _ _).symm v) ≫
      G.mapCochainComplexPlus.map (adjArrow p ((p.homEquiv _ _).symm u)) := by
  apply (CochainComplex.Plus.ι E).map_injective
  apply HomologicalComplex.from_single_hom_ext
  change (adjArrow a ((a.homEquiv _ _).symm (v ≫ G.map u ≫ e.hom.app N))).hom.f 0 ≫
    e.inv.app N = (adjArrow q ((q.homEquiv _ _).symm v)).hom.f 0 ≫
      G.map ((adjArrow p ((p.homEquiv _ _).symm u)).hom.f 0)
  simp only [adjArrow_zero, Equiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id_app,
    Functor.comp_obj, Category.comp_id]
end

lemma pull_eq {D E : Type (u+1)} [Category.{u+1} D] [Category.{u+1} E]
    [Abelian D] [Abelian E] [EnoughInjectives D] [EnoughInjectives E]
    {B : Type*} [Category* B] [Abelian B]
    {L : E ⥤ D} {R : D ⥤ E} [L.Additive] [R.Additive]
    {G : E ⥤ B} {H : D ⥤ B} [G.Additive] [H.Additive]
    (e : R ⋙ G ≅ H) [IsIso (comparison e)]
    (a : L ⊣ R) (b : derive L ⊣ derive R) (hc : compatible a b)
    {M : E} {N : D} (f : L.obj M ⟶ N) :
    (derive G).map (b.homEquiv _ _ ((onSingle L hc.1 M).hom ≫ (singleFunctor _ 0).map f)) ≫
      inv ((comparison e).app (one N)) = derivedSectionMap e (adjArrow a f) := by
  rw [adjArrow_derived a b hc]
  rfl

section
variable {C D E : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D] [Category.{u+1} E]
    [Abelian C] [Abelian D] [Abelian E]
    [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
    {B : Type*} [Category* B] [Abelian B]
    {F : C ⥤ D} {G : D ⥤ E} {J : C ⥤ E} [F.Additive] [G.Additive] [J.Additive]
    {P : D ⥤ C} {R : E ⥤ D} {S : E ⥤ C} [P.Additive] [R.Additive] [S.Additive]
    {H : E ⥤ B} {I : D ⥤ B} {T : C ⥤ B}
    [H.Additive] [I.Additive] [T.Additive]

def pullMap (d : G ⋙ H ≅ I) [IsIso (comparison d)]
    (q : R ⊣ G) (r : derive R ⊣ derive G) (hc : compatible q r)
    {L : E} {M : D} (v : L ⟶ G.obj M) :
    (derive H).obj (one L) ⟶ (derive I).obj (one M) :=
  (derive H).map (r.homEquiv _ _ ((onSingle R hc.1 L).hom ≫
    (singleFunctor _ 0).map ((q.homEquiv _ _).symm v))) ≫ inv ((comparison d).app (one M))

lemma pullMap_comp (e : F ⋙ G ≅ J) (d : G ⋙ H ≅ I) (b : J ⋙ H ≅ T) (a : F ⋙ I ≅ T)
    [IsIso (comparison d)] [IsIso (comparison b)] [IsIso (comparison a)]
    (h : ∀ X, b.inv.app X ≫ H.map (e.inv.app X) =
      a.inv.app X ≫ d.inv.app (F.obj X))
    (p : P ⊣ F) (q : R ⊣ G) (k : S ⊣ J)
    (p' : derive P ⊣ derive F) (q' : derive R ⊣ derive G) (k' : derive S ⊣ derive J)
    (hp : compatible p p') (hq : compatible q q') (hk : compatible k k')
    {L : E} {M : D} {N : C} (v : L ⟶ G.obj M) (u : M ⟶ F.obj N) :
    pullMap d q q' hq v ≫ pullMap a p p' hp u =
      pullMap b k k' hk (v ≫ G.map u ≫ e.hom.app N) := by
  unfold pullMap
  rw [pull_eq _ q _ hq, pull_eq _ p _ hp, pull_eq _ k _ hk]
  exact sectionMap_comp e d b a h _ _ _ (adjArrow_comp e p q k v u)
end

theorem composition : Specs.GeoVolumeTwo.EtaPullComposition.composition.{u} := by
  intro c s X Y Z p q a w hp hq ha h L M N v u' n
  have := s.add p
  have := s.add q
  have := s.add a
  unfold pullCohomology
  rw [← Functor.map_comp]
  exact congrArg (homologyFunctor AddCommGrpCat.{u} n).map
    (pullMap_comp (directComp AddCommGrpCat c p q a w)
      (sectionsIso AddCommGrpCat c q) (sectionsIso AddCommGrpCat c a)
      (sectionsIso AddCommGrpCat c p) h (s.adj p) (s.adj q) (s.adj a)
      (s.derivedAdj p) (s.derivedAdj q) (s.derivedAdj a)
      (s.law p) (s.law q) (s.law a) v u')
end GeoVolumeTwo.EtaPullComposition
