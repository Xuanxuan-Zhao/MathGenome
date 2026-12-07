import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatGeometricallyRegularFibers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace SchemeFoundations

theorem smooth_iff_flat_and_geometricallyRegularFibers :
    Specs.SchemeFoundations.smoothIffFlatAndGeometricallyRegularFibers.{u} := by
  intro X S f hf
  have fiberCriterion (s : S) :
      Smooth (f.fiberToSpecResidueField s) ↔
        GeometricallyRegularOverField (k := S.residueField s) (f.fiberToSpecResidueField s) := by
    have : LocallyOfFiniteType (f.fiberToSpecResidueField s) :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd f (S.fromSpecResidueField s)))
    exact smooth_iff_geometricallyRegularOverField (k := S.residueField s)
      (f.fiberToSpecResidueField s)
  constructor
  · intro hs
    refine ⟨inferInstance, fun s => (fiberCriterion s).mp ?_⟩
    exact inferInstanceAs (Smooth (pullback.snd f (S.fromSpecResidueField s)))
  · rintro ⟨hflat, hregular⟩
    exact Smooth.of_smooth_fiberToSpecResidueField f
      (fun s => (fiberCriterion s).mpr (hregular s))

end SchemeFoundations
