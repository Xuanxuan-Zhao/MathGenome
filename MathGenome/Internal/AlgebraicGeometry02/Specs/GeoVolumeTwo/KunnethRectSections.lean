import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZFlat
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundleSpecs (unit)
open LinearAlgebraicGroups.Specs.OrderedCechComparison (coefficientPresheaf)
open scoped TensorProduct
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.KunnethRectSections
open _root_.GeoVolumeTwo
variable {k : Type u} [Field k] (X Y : SchemeOverRing k)

abbrev coeff := coefficientPresheaf (X := X) (unit X.left)
abbrev pair : SchemeOverRing k := Over.mk (pullback.fst X.hom Y.hom ≫ X.hom)
abbrev rect (U : X.left.Opens) (V : Y.left.Opens) :=
  pullback.fst X.hom Y.hom ⁻¹ᵁ U ⊓ pullback.snd X.hom Y.hom ⁻¹ᵁ V

abbrev Family := ∀ (U : X.left.Opens) (V : Y.left.Opens) (W : (pair X Y).left.Opens),
  IsAffineOpen U → IsAffineOpen V → W = rect X Y U V →
  ((coeff X).obj (op U) ⊗[k] (coeff Y).obj (op V)) ≃ₗ[k] (coeff (pair X Y)).obj (op W)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def Pure (e : Family X Y) : Prop :=
  ∀ U V W hU hV hW (a : (coeff X).obj (op U)) (b : (coeff Y).obj (op V)),
    e U V W hU hV hW (a ⊗ₜ[k] b) =
      (show Γ((pair X Y).left, W) from
        (pullback.fst X.hom Y.hom).appLE U W (hW.le.trans inf_le_left) a *
        (pullback.snd X.hom Y.hom).appLE V W (hW.le.trans inf_le_right) b)

def Natural (e : Family X Y) : Prop :=
  ∀ U V W hU hV hW U' V' W' hU' hV' hW'
    (i : U' ≤ U) (j : V' ≤ V) (l : W' ≤ W) z,
    (coeff (pair X Y)).map (homOfLE l).op (e U V W hU hV hW z) =
      e U' V' W' hU' hV' hW' (TensorProduct.map
        ((coeff X).map (homOfLE i).op).hom ((coeff Y).map (homOfLE j).op).hom z)

def comparison : Prop :=
  ∀ {k : Type u} [Field k] (X Y : SchemeOverRing k),
    ∃ e : Family X Y, Pure X Y e ∧ Natural X Y e
end Specs.GeoVolumeTwo.KunnethRectSections
