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

namespace Specs.GeoVolumeTwo.EtaMiddleRoof
open _root_.GeoVolumeTwo.Etale.CechCup
open DerivedCategory.Plus
attribute [local instance] Cech.coproducts

def result : Prop :=
  ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R]
    [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
    [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf X R)) [(constantMod X R).Additive]
    (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
    (e : (Derived.derive (constantMod X R)).prod (Derived.derive (constantMod X R)) ⋙
      T.derived ≅ S.derived ⋙ Derived.derive (constantMod X R))
    (s : ∀ i, gen (ModSheaf X R) i ≅ (Derived.derive (constantMod X R)).obj (generator R i))
    (w : generator R 0 ⟶ (Derived.RGamma (ModuleCat.{u} R) X).obj (gen (ModSheaf X R) 0)),
    Normalized X R S T b e s → SectionOne X R w → Laws R S T b e s w →
    ∀ {U : X.Etale}, IsTerminal U → ∀ {ι : Type u} (V : ι → Over U), Cech.Covers V →
    ∀ (A L : ModSheaf X R) (f : A ⟶ L) (g : L ⟶ A) (zero : f ≫ g = 0)
      (h : (ShortComplex.mk f g zero).ShortExact)
      (x : (P R V).X 1 ⟶ 𝟙_ (ModSheaf X R)) (y : (P R V).X 1 ⟶ A)
      (hx : Closed (P R V) 1 x) (hy : Closed (P R V) 1 y)
      (a : Class R (𝟙_ (ModSheaf X R)) 1) (a' : Class R A 1),
      Represents R V 1 x hx a → Represents R V 1 y hy a' →
      ∀ u : (P R V).X 1 ⟶ L, u ≫ g = y →
      (P R V).d 2 1 ≫ u = (aw R V 1 1 2 rfl x y ≫ (λ_ A).hom) ≫ f →
      ∀ z : (Derived.H (ModuleCat.{u} R) X 2).obj ((𝟙_ (ModSheaf X R)) ⊗ A),
        ((H R (↑(1+1 : ℕ) : ℤ)).map
          ((Derived.RGamma (ModuleCat.{u} R) X).map (targetMap T (𝟙_ (ModSheaf X R)) A 0 0 0 rfl))).hom z =
        Classes.recast R (Nat.cast_add (R := ℤ) 1 1)
          (K := (Derived.RGamma (ModuleCat.{u} R) X).obj
            (T.derived.obj (gen (ModSheaf X R) 0, (singleFunctor (ModSheaf X R) 0).obj A)))
          (evalPlus R (↑(1 : ℕ)+↑(1 : ℕ) : ℤ) (cupHom R S (pair b e b.counit b.counit)
            (↑(1 : ℕ)) (↑(1 : ℕ)) (globalHom R b s a) (globalHom R b s a'))) →
      ((Derived.H (ModuleCat.{u} R) X 2).map (λ_ A).hom).hom z =
        ((H R 0).homologySequenceδ
          ((Derived.RGamma (ModuleCat.{u} R) X).mapTriangle.obj (Derived.triangle h))
          1 2 rfl).hom (globalClass R b s a')

end Specs.GeoVolumeTwo.EtaMiddleRoof
