import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Basic

open CategoryTheory Limits
universe u

namespace Specs.GeoVolumeTwo.ModuleShiftGeneration

attribute [local instance] HasDerivedCategory.standard

def generatorTest : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B]
    (F G : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [F.CommShift ℤ] [G.CommShift ℤ] [F.Additive] [G.Additive]
    [F.IsTriangulated] [G.IsTriangulated]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G]
    (η : F ⟶ G),
    (∀ j : ℤ, IsIso (η.app ((DerivedCategory.singleFunctor (ModuleCat.{u} A) j).obj
      (ModuleCat.of A A)))) → IsIso η

end Specs.GeoVolumeTwo.ModuleShiftGeneration
