import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCupFoundation

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
universe u
noncomputable section
attribute [local instance] GeoVolumeTwo.Etale.tensorW Sheaf.monoidalCategory Sheaf.symmetricCategory
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Specs.GeoVolumeTwo.EtaCup
open _root_.GeoVolumeTwo.Etale.Cup _root_.GeoVolumeTwo.Etale.Derived
open _root_.GeoVolumeTwo.Etale.Cup.Classes
def globalSigned : Prop := ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R]
    [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf X R)),
    ∃ (_ : (constantMod X R).Additive)
      (a : constantMod X R ⊣ sections (ModuleCat.{u} R) X)
      (b : derive (constantMod X R) ⊣ RGamma (ModuleCat.{u} R) X),
      compatible a b ∧
      ∃ e : (derive (constantMod X R)).prod (derive (constantMod X R)) ⋙ T.derived ≅
          S.derived ⋙ derive (constantMod X R),
      ∃ (s : ∀ i, gen (ModSheaf X R) i ≅ (derive (constantMod X R)).obj (generator R i))
        (d : T.derived ≅ CategoryTheory.Prod.swap _ _ ⋙ T.derived),
        Compatible T R S e s ∧ IsSwap T d ∧
        (∀ (i j : ℤ) (K M : DerivedCategory.Plus (ModSheaf X R))
          (f : generator R i ⟶ (RGamma (ModuleCat.{u} R) X).obj K)
          (g : generator R j ⟶ (RGamma (ModuleCat.{u} R) X).obj M),
          transpose R b s (cupHom R S (pair b e b.counit b.counit) i j f g) =
            multiply T (transpose R b s f) (transpose R b s g)) ∧
        Signed T R S b e d

end Specs.GeoVolumeTwo.EtaCup
end
