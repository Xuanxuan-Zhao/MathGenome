import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ContractedInjection

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open GeoVolumeTwo

universe u
namespace GeoVolumeTwo

def contractedCurves {X Y : Scheme.{u}} (f : Y ⟶ X) : Set Y :=
  {y | Order.height y = 1 ∧ IsClosed ({f y} : Set X)}

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.ValuationDrop

/-- Following any one contracted curve, with every center over its original image,
eventually eliminates it without introducing new contracted curves. -/
def reduction : Prop :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] (f : Y ⟶ X),
    IsNormalModification f → isNormal X → schemeDimension X = 2 →
    HasFiniteSurfaceModels X → ∀ y ∈ contractedCurves f,
    ∃ (Z T : Scheme.{u}) (b : Z ⟶ X) (p : T ⟶ Y) (q : T ⟶ Z) (n : ℕ),
      PointSequence X {f y} true Z b n ∧ IsNormalModification b ∧
      IsNormalModification p ∧ IsNormalModification q ∧ p ≫ f = q ≫ b ∧
      Set.MapsTo p (contractedCurves q) (contractedCurves f) ∧
      Set.InjOn p (contractedCurves q) ∧ y ∉ p '' contractedCurves q ∧
      (contractedCurves q).ncard < (contractedCurves f).ncard

end Specs.GeoVolumeTwo.ValuationDrop
