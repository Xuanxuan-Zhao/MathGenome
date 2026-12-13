import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPullDerivedExchange
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSlice

open CategoryTheory AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus
universe u
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.EtaPullDerivedExchange

/-- Taking a mate preserves compatibility with the two composite derivation maps. -/
private lemma mateSquare
    {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    [Abelian B] [Abelian C] [Abelian D] [Abelian E]
    [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
    {L : B ⥤ C} {M : D ⥤ E} {R : C ⥤ B} {S : E ⥤ D}
    {G : B ⥤ D} {J : C ⥤ E}
    [L.Additive] [M.Additive] [R.Additive] [S.Additive] [G.Additive] [J.Additive]
    (a : L ⊣ R) (b : M ⊣ S) (a' : derive L ⊣ derive R) (b' : derive M ⊣ derive S)
    (ha : compatible a a') (hb : compatible b b')
    (α : R ⋙ G ⟶ J ⋙ S) (α' : derive R ⋙ derive G ⟶ derive J ⋙ derive S)
    (hs : ∀ K : CochainComplex.Plus C,
      G.rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj K) ≫
      (derive G).map (R.rightDerivedFunctorPlusUnit.app K) ≫ α'.app (Q.obj K) =
      Q.map (α.mapCochainComplexPlus.app K) ≫
        S.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) ≫
        (derive S).map (J.rightDerivedFunctorPlusUnit.app K))
    (K : CochainComplex.Plus B) :
    M.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj K) ≫
      (derive M).map (G.rightDerivedFunctorPlusUnit.app K) ≫
      ((mateEquiv a' b').symm α').app (Q.obj K) =
    Q.map (((mateEquiv a b).symm α).mapCochainComplexPlus.app K) ≫
      J.rightDerivedFunctorPlusUnit.app (L.mapCochainComplexPlus.obj K) ≫
      (derive J).map (L.rightDerivedFunctorPlusUnit.app K) := by
  have := hb.1
  rw [EtaSlice.derivedMate_unit a b a' b' ha hb α α' hs K,
    Category.assoc, IsIso.hom_inv_id_assoc]

theorem exchange : Specs.GeoVolumeTwo.EtaPullDerivedExchange.exchange.{u} := by
  intro R _ _ _ c s B Z Y S r q f y w X
  letI := s.add r
  letI := s.add q
  letI := s.add f
  letI := s.add y
  letI := s.compIso r q _ rfl
  let A := ModuleCat.{u} R
  let β := Etale.baseChange (c := c) s.adj w
  let γ := (mateEquiv (s.adj q) (s.adj f)).symm β
  refine ⟨γ.mapCochainComplexPlus.app X, ?_, ?_⟩
  · intro n
    change γ.app (X.obj.X n) = _
    unfold γ β Etale.baseChange
    rw [iterated_mateEquiv_conjugateEquiv_symm]
    rfl
  · exact mateSquare (s.adj q) (s.adj f) (s.derivedAdj q) (s.derivedAdj f)
      (s.law q) (s.law f) β (s.bc w)
      (mateSquare (s.adj r) (s.adj y) (s.derivedAdj r) (s.derivedAdj y)
        (s.law r) (s.law y)
        ((directComp A c r q _ rfl).hom ≫ (directComp A c f y _ w).inv)
        ((s.comp r q _ rfl).hom ≫ (s.comp f y _ w).inv)
        (EtaSlice.squareLaw (directComp A c r q _ rfl) (directComp A c f y _ w))) X

end GeoVolumeTwo.EtaPullDerivedExchange
