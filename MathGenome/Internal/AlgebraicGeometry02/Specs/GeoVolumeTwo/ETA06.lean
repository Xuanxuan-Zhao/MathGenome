import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA10

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus
open scoped AlgebraicGeometry
universe u
attribute [local instance] HasDerivedCategory.standard
namespace Specs.GeoVolumeTwo.ETA06

def result : Prop :=
  ∀ {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
    {W X Y S : Scheme.{u}} {p : W ⟶ X} {r : W ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    [QuasiCompact f] [QuasiSeparated f] [Smooth g] (h : IsPullback p r f g)
    (F : AbSheaf X), torsionAb F →
    (∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Point X Ω)
      (a : (stalkAb x).obj F), IsUnit (addOrderOf a : Γ(Y, ⊤))) →
    ∀ q : ℕ, IsIso ((homologyFunctor _ (q : ℤ)).map
      ((s.bc h.w).app ((singleFunctor _ 0).obj F)))

end Specs.GeoVolumeTwo.ETA06
