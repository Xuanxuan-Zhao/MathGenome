import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceDivisorIntersection
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NilpotentCartierThickeningLayers
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ExceptionalPointConormal
import Mathlib.AlgebraicGeometry.Morphisms.Flat

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Specs.SchemeFoundations.CartierConormalFrameTransport

open _root_.SchemeFoundations.DivisorSpecs
open _root_.SchemeFoundations.LineBundleSpecs (dual sectionMap)
open SurfaceDivisorIntersection (RepresentsEffective)
open NilpotentCartierThickeningLayers
  (thickening thickeningι LayerComparison FrameSystem layerChartValue)
open ExceptionalPointConormal (pullSection)

/-- The inverse image Cartier ideal and its regular equations on affine refinements. -/
def flatPullbackCartierEquationsType : Prop :=
  ∀ {X W : Scheme.{u}} (a : W ⟶ X) [Flat a] (I : X.IdealSheafData),
    IsEffectiveCartier I →
    IsEffectiveCartier (I.comap a) ∧
    ∀ (U : X.affineOpens) (V : W.affineOpens) (h : V.1 ≤ a ⁻¹ᵁ U.1)
      (r : Γ(X, U.1)), r ∈ nonZeroDivisors _ → I.ideal U = Ideal.span {r} →
      let t := a.appLE U.1 V.1 h r
      t ∈ nonZeroDivisors _ ∧ (I.comap a).ideal V = Ideal.span {t}

/-- The inverse Cartier line on the first thickening is the conormal, with
the fractional frame given by a local equation mapping to its square-zero class. -/
def inverseCartier_conormalIsoType : Prop :=
  ∀ {X W : Scheme.{u}} [IsIntegral X] (a : W ⟶ X) [Flat a]
    {I : X.IdealSheafData} {hI : IsEffectiveCartier I} {D : CartierDiv X},
    RepresentsEffective ⟨I, hI⟩ D →
    ∀ {L : (thickening (I.comap a) 1).Modules}
      (e : LayerComparison (I.comap a) 1 L), FrameSystem (I.comap a) L e →
    let J := I.comap a
    ∃ c : (Scheme.Modules.pullback (thickeningι J 1 ≫ a)).obj (associatedModule (-D)) ≅ L,
      ∀ (U : X.affineOpens) [Nonempty U.1]
        (V : W.affineOpens) (h : V.1 ≤ a ⁻¹ᵁ U.1)
        (r : Γ(X, U.1)), r ∈ nonZeroDivisors _ → I.ideal U = Ideal.span {r} →
        ∃ (s : FractionalSection (-D) U.1)
          (t : Γ(L, (thickeningι J 1) ⁻¹ᵁ V.1)),
          (∀ x : U.1, fractionalValue s x = X.germToFunctionField U.1 r) ∧
          IsIso (sectionMap t) ∧
          t = L.presheaf.map (homOfLE ((thickeningι J 1).preimage_mono h)).op
            (pullSection c.hom ((toAssociatedModule (-D)).app (.op U.1) s)) ∧
          layerChartValue J e V.1 t = (thickeningι J 2).app V.1 (a.appLE U.1 V.1 h r)

/-- The pullback of the inverse Cartier line is the dual of the pulled-back line. -/
def pullback_cartier_dualType : Prop :=
  ∀ {X T : Scheme.{u}} [IsIntegral X] (b : T ⟶ X) (D : CartierDiv X),
    Nonempty ((Scheme.Modules.pullback b).obj (associatedModule (-D)) ≅
      dual ((Scheme.Modules.pullback b).obj (associatedModule D)))

end Specs.SchemeFoundations.CartierConormalFrameTransport
