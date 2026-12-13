import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDerived

open CategoryTheory AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace Specs.GeoVolumeTwo.EtaPullDerivedExchange

def exchange : Prop :=
  ∀ (R : Type u) [Field R] [Finite R] [∀ T : Scheme.{u}, EnoughInjectives (ModSheaf T R)]
    {c : continuousChange.{u}} (s : System (ModuleCat.{u} R) c)
    {B Z Y S : Scheme.{u}} {r : B ⟶ Z} {q : Z ⟶ Y} {f : B ⟶ S} {y : S ⟶ Y}
    (w : r ≫ q = f ≫ y) (X : CochainComplex.Plus (ModSheaf Y R)),
    letI := s.add r
    letI := s.add q
    letI := s.add f
    letI := s.add y
    let A := ModuleCat.{u} R
    let t := ((conjugateIsoEquiv ((s.adj q).comp (s.adj r))
      ((s.adj y).comp (s.adj f))).symm
      (directComp A c r q _ rfl ≪≫ (directComp A c f y _ w).symm)).hom
    let τ := (mateEquiv (s.derivedAdj q) (s.derivedAdj f)).symm (s.bc w)
    let V := (inverseImage A y).mapCochainComplexPlus.obj X
    let U := (inverseImage A q).mapCochainComplexPlus.obj X
    ∃ tX : (inverseImage A f).mapCochainComplexPlus.obj V ⟶
        (inverseImage A r).mapCochainComplexPlus.obj U,
      (∀ n, tX.hom.f n = t.app (X.obj.X n)) ∧
      (inverseImage A f).rightDerivedFunctorPlusUnit.app V ≫
        (s.pull f).map ((inverseImage A y).rightDerivedFunctorPlusUnit.app X) ≫
        τ.app (Q.obj X) =
      Q.map tX ≫ (inverseImage A r).rightDerivedFunctorPlusUnit.app U ≫
        (s.pull r).map ((inverseImage A q).rightDerivedFunctorPlusUnit.app X)

end Specs.GeoVolumeTwo.EtaPullDerivedExchange
