import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCechCup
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
namespace Specs.GeoVolumeTwo.EtaCechAdjunctionShift
variable (X : Scheme.{u}) (R : Type u) [Field R]
local notation "D" => ModSheaf X R

def transferFor : Prop :=
  ∀ [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
    [MonoidalPreadditive D] [HasCoproducts.{0} D]
    (S : Descent (ModuleCat.{u} R)) (T : Descent D) [(constantMod X R).Additive]
    (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
    (e : (Derived.derive (constantMod X R)).prod (Derived.derive (constantMod X R)) ⋙
      T.derived ≅ S.derived ⋙ Derived.derive (constantMod X R))
    (s : ∀ i, gen D i ≅ (Derived.derive (constantMod X R)).obj (generator R i))
    (w : generator R 0 ⟶ (Derived.RGamma (ModuleCat.{u} R) X).obj (gen D 0)),
    Normalized X R S T b e s → SectionOne X R w → Laws R S T b e s w →
      ∀ (E : ShortComplex D) (hE : E.ShortExact) (n : ℕ)
        (a : Class R E.X₃ n) (c : Class R E.X₁ (n+1)),
      (signedClass R c)⟦(1 : ℤ)⟧' =
        ((singleFunctors D).shiftIso 1 n (↑(n+1 : ℕ)) (by omega)).hom.app (𝟙_ D) ≫
          signedClass R a ≫ (Derived.triangle hE).mor₃ →
      (globalHom R b s c)⟦(1 : ℤ)⟧' =
        ((singleFunctors (ModuleCat.{u} R)).shiftIso 1 n (↑(n+1 : ℕ)) (by omega)).hom.app
          (𝟙_ (ModuleCat.{u} R)) ≫ globalHom R b s a ≫
          ((Derived.RGamma (ModuleCat.{u} R) X).mapTriangle.obj (Derived.triangle hE)).mor₃
def transfer : Prop := ∀ (X : Scheme.{u}) (R : Type u) [Field R], transferFor X R
end Specs.GeoVolumeTwo.EtaCechAdjunctionShift
