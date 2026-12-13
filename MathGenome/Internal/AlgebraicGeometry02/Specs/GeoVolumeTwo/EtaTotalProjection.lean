import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCup
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaForget

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup GeoVolumeTwo.Etale.Cup.Classes DerivedCategory.Plus
universe u
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory
open MonoidalCategory HomologicalComplex
namespace Specs.GeoVolumeTwo.EtaTotalProjection

def totalProjection : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (R : Type u) [Field R] [Finite R]
    [EnoughInjectives (ModuleCat.{u} R)] [EnoughInjectives (ModSheaf X R)]
    [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
    [(constantMod X R).Additive] (ht : IsTerminal (terminalObject X)),
  let F := constantMod X R
  let H := Derived.sections (ModuleCat.{u} R) X
  let a : F ⊣ H := constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) ht
  (∀ (M : ModuleCat.{u} R) (J : ModSheaf X R) [Injective J] (n : ℕ), 0 < n →
    IsZero ((Derived.higher H n).obj (F.obj M ⊗ J))) →
  ∀ [hm : ∀ (M : ModuleCat.{u} R) (J : ModSheaf X R) [Injective J],
    IsIso (constantTensor X R M (H.obj J))],
  (∀ (M : ModuleCat.{u} R) (J : ModSheaf X R) [Injective J],
    IsIso (a.homEquiv _ _ (inv (constantTensor X R M (H.obj J)) ≫
      (𝟙 (F.obj M) ⊗ₘ a.counit.app J)))) →
  ∀ (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf X R))
    (K : CochainComplex.Plus (ModuleCat.{u} R)) (I : CochainComplex.Plus (ModSheaf X R))
    [∀ i, Injective (I.obj.X i)],
  let A := F.mapCochainComplexPlus
  let B := H.mapCochainComplexPlus
  let G := F.mapHomologicalComplex (.up ℤ)
  let L := B.obj I
  ∀ (v : HomologicalComplex.tensorObj (G.obj K.obj) (G.obj L.obj) ≅ G.obj (HomologicalComplex.tensorObj K.obj L.obj))
    (w : T.bounded.obj (A.obj K,A.obj L) ≅ A.obj (S.bounded.obj (K,L))),
  (∀ (i j n : ℤ) (h : i+j=n),
    ιTensorObj (G.obj K.obj) (G.obj L.obj) i j n h ≫ v.hom.f n =
      constantTensor X R (K.obj.X i) (L.obj.X j) ≫ F.map (ιTensorObj K.obj L.obj i j n h)) →
  w.hom.hom = T.total.hom.app (A.obj K,A.obj L) ≫ v.hom ≫
    G.map (S.total.inv.app (K,L)) →
  IsIso (H.rightDerivedFunctorPlusUnit.app (T.bounded.obj (A.obj K,I))) ∧
  IsIso (a.unit.mapCochainComplexPlus.app (S.bounded.obj (K,L)) ≫
    B.map (w.inv ≫ T.bounded.map (X := (A.obj K,A.obj L)) (Y := (A.obj K,I))
      (𝟙 _, a.counit.mapCochainComplexPlus.app I)))

end Specs.GeoVolumeTwo.EtaTotalProjection
