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
open GeoVolumeTwo.Etale.CechCup
namespace Specs.GeoVolumeTwo.EtaCechTensorShift
def signedProduct : Prop :=
  ∀ (X : Scheme.{u}) (R : Type u) [Field R] [Finite R]
    [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    (T : Descent (ModSheaf X R))
    (A B : ModSheaf X R) (p q : ℕ) (a : Class R A p) (a' : Class R B q)
    (c : Class R (A ⊗ B) (p+q)),
    c ≫ targetMap T A B p q (p+q) rfl = Classes.multiply T a a' →
    signedClass R c ≫ targetMap T A B 0 0 0 rfl =
      eqToHom (congrArg (gen (ModSheaf X R)) (Nat.cast_add (R := ℤ) p q)) ≫
        Classes.multiply T (signedClass R a) (signedClass R a')
end Specs.GeoVolumeTwo.EtaCechTensorShift
