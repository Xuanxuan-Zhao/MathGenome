import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGm
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RepresentableProjectivePoints

open AlgebraicGeometry CategoryTheory Opposite GeoVolumeTwo.Etale
open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RepresentableProjectivePoints
universe u
namespace Specs.GeoVolumeTwo.EtaPicFrameSheaf
set_option backward.isDefEq.respectTransparency false

def descent : Prop :=
  ∀ (_d : rootsDescent.{u}) (X : Scheme.{u}) (L : LineBundle X)
    (F : X.Etaleᵒᵖ ⥤ Type u)
    (b : ∀ U : X.Etale, F.obj (op U) ≃
      (unit U.left ≅ (Scheme.Modules.pullback U.hom).obj L.val)),
    (∀ {W U : X.Etale} (f : W ⟶ U) (x : F.obj (op U)),
      (b W (F.map f.op x)).hom.app ⊤ (1 : Γ(W.left, ⊤)) =
      ((Scheme.Modules.pullbackComp f.left U.hom ≪≫
        Scheme.Modules.pullbackCongr f.w).hom.app L.val).app ⊤
        (pullSection f.left ((b U x).hom.app ⊤ (1 : Γ(U.left, ⊤))))) →
    Presheaf.IsSheaf X.smallEtaleTopology F

end Specs.GeoVolumeTwo.EtaPicFrameSheaf
