import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory
universe u
namespace Specs.GeoVolumeTwo.FiniteLineTrivialization

def trivialize : Prop :=
  ∀ {Y X : Scheme.{u}} (q : Y ⟶ X) [IsFinite q]
    (L : SchemeFoundations.LineBundleSpecs.LineBundle Y) (x : X),
    ∃ (U : X.Opens) (_ : x ∈ U) (s : Γ(L.val, q ⁻¹ᵁ U)),
      ∀ (W : Y.Opens) (h : W ≤ q ⁻¹ᵁ U),
        Function.Bijective (fun r : Γ(Y,W) =>
          r • L.val.presheaf.map (homOfLE h).op s)

end Specs.GeoVolumeTwo.FiniteLineTrivialization
