import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCechCup

open CategoryTheory Pretriangulated MonoidalCategory GeoVolumeTwo.Etale.Cup
open DerivedCategory.Plus
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Specs.GeoVolumeTwo.EtaCechEvaluationShift

def evaluationShift : Prop :=
  ∀ (R : Type u) [Field R] [Finite R]
    (T : Triangle (DerivedCategory.Plus (ModuleCat.{u} R))) (n : ℕ)
    (f : generator R n ⟶ T.obj₃) (g : generator R (n+1) ⟶ T.obj₁),
    g⟦(1 : ℤ)⟧' =
      (((singleFunctors (ModuleCat.{u} R)).shiftIso 1 n (n+1) (by omega)).hom.app
        (𝟙_ (ModuleCat.{u} R))) ≫ f ≫ T.mor₃ →
    ((H R 0).homologySequenceδ T n (n+1 : ℤ) rfl).hom (evalPlus R n f) =
      evalPlus R (n+1) g

end Specs.GeoVolumeTwo.EtaCechEvaluationShift
