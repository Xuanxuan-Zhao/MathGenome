import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGm
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsorCoh
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps

open AlgebraicGeometry CategoryTheory Opposite
open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Torsors
universe u
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Specs.GeoVolumeTwo.EtaPicTransitionDescent
def transition : Prop :=
  ∀ (d : rootsDescent.{u}) (X : Scheme.{u}) (P : Torsor (Gm d X))
    {ι : Type u} (V : ι → Over (topObj X)), Cech.Covers V →
    ∀ s : ∀ i, Pts P (V i).left,
    ∃ (L : LineBundle X)
      (t : ∀ i, unit (V i).left.left ≅ (Scheme.Modules.pullback (V i).left.hom).obj L.val),
    ∀ i j (W : X.Etale) (f : W ⟶ (V i).left) (g : W ⟶ (V j).left),
      let r : Roots 0 W.left := difference P V s i j W f g
      (r.toMul.val.val : Γ(W.left, ⊤)) •
        ((Scheme.Modules.pullbackComp f.left (V i).left.hom ≪≫
          Scheme.Modules.pullbackCongr f.w).hom.app L.val).app ⊤
          (pullSection f.left ((t i).hom.app ⊤ (1 : Γ((V i).left.left, ⊤)))) =
        ((Scheme.Modules.pullbackComp g.left (V j).left.hom ≪≫
          Scheme.Modules.pullbackCongr g.w).hom.app L.val).app ⊤
          (pullSection g.left ((t j).hom.app ⊤ (1 : Γ((V j).left.left, ⊤))))
end Specs.GeoVolumeTwo.EtaPicTransitionDescent
