import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ExceptionalPointConormal
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NilpotentCartierThickeningLayers

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Specs.SchemeFoundations.CartierSquareZeroChartTransport

open SchemeFoundations.LineBundleSpecs (unit)
open Specs.SchemeFoundations.ExceptionalPointConormal (pullSection)
open Specs.SchemeFoundations.NilpotentCartierThickeningLayers
  (thickening thickeningι LayerComparison layerChartValue)

/-- A map into the structure module whose sections vanish on the closed
subscheme induces a map to the conormal layer after pullback. On an open of
the first thickening, its value represents the pullback function modulo
the square of the pulled-back ideal. -/
def mapToConormal_with_chartType : Prop :=
  ∀ {X W : Scheme.{u}} (a : W ⟶ X) (I : X.IdealSheafData)
    {A : X.Modules} (v : A ⟶ unit X)
    (_ : ∀ (U : X.Opens) (s : Γ(A, U)), I.subschemeι.app U (v.app U s) = 0)
    {L : (thickening (I.comap a) 1).Modules} (e : LayerComparison (I.comap a) 1 L),
    let J := I.comap a
    let j₁ := thickeningι J 1
    let j₂ := thickeningι J 2
    let b := j₁ ≫ a
    ∃ f : (Scheme.Modules.pullback b).obj A ⟶ L,
      ∀ (U : X.Opens) (V : W.Opens) (h : V ≤ a ⁻¹ᵁ U) (s : Γ(A, U)),
        let h₁ : j₁ ⁻¹ᵁ V ≤ b ⁻¹ᵁ U := j₁.preimage_mono h
        layerChartValue J e V (L.presheaf.map (homOfLE h₁).op (pullSection f s)) =
          j₂.app V (a.appLE U V h (v.app U s))

end Specs.SchemeFoundations.CartierSquareZeroChartTransport
