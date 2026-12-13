import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaMiddleNerve

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup GeoVolumeTwo.Etale.CechCup GeoVolumeTwo.Etale.Torsors
open DerivedCategory.Plus
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory Cech.coproducts

namespace Specs.GeoVolumeTwo.EtaMiddleHOne
variable (X : Scheme.{u}) (R : Type u) [Field R] [Finite R]
local notation "D" => ModSheaf X R
def comparison : Prop :=
  ∀ [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
    [MonoidalPreadditive D] [HasCoproducts.{0} D]
    (S : Descent (ModuleCat.{u} R)) (T : Descent D) [(constantMod X R).Additive]
    (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
    (e : (Derived.derive (constantMod X R)).prod (Derived.derive (constantMod X R)) ⋙
      T.derived ≅ S.derived ⋙ Derived.derive (constantMod X R))
    (s : ∀ i, gen D i ≅ (Derived.derive (constantMod X R)).obj (generator R i))
    (w : generator R 0 ⟶ (Derived.RGamma (ModuleCat.{u} R) X).obj (gen D 0)),
    Normalized X R S T b e s → SectionOne X R w → Laws R S T b e s w →
    ∃ c : Derived.H (ModuleCat.{u} R) X 1 ⋙ Coefficients.underlying R ≅
        Coefficients.drop R X ⋙ Derived.H AddCommGrpCat.{u} X 1,
    ∀ (A : D) (B : AbSheaf X) (i : (Coefficients.drop R X).obj A ≅ B)
      (P' : Torsor B) {ι : Type u} (V : ι → Over (topObj X)), Cech.Covers V →
    ∀ (t : ∀ j, Pts P' (V j).left) (x : (P R V).X 1 ⟶ A) (hx : Closed (P R V) 1 x)
      (a : Class R A 1), MiddleNerve.Differences R V i P' t x →
      CechCup.Represents R V 1 x hx a →
      CechImage V (difference P' V t)
        ((Derived.H AddCommGrpCat.{u} X 1).map i.hom
          (c.hom.app A (globalClass R b s a)))

def result : Prop := ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R], comparison X R
end Specs.GeoVolumeTwo.EtaMiddleHOne
