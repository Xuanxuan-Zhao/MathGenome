import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MODA01
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.AlgebraicGeometry.Group.Abelian

open AlgebraicGeometry CategoryTheory
universe u

namespace GeoVolumeTwo.MOD01

theorem structureTheorem {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A]
    (h : IsAbelianVariety A) :
    Smooth A.hom ∧ IsCommMonObj A ∧ ClassicallyProjective A.hom := by
  haveI : IsProper A.hom := h.1
  haveI : GeometricallyIntegral A.hom := h.2
  haveI : GrpObj (Over.mk A.hom) := inferInstanceAs (GrpObj A)
  have hs := smooth_of_grpObj A.hom
  haveI : GeometricallyConnected A.hom := by
    constructor
    intro K _ y Z fst snd sq
    haveI : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral y fst snd sq
    infer_instance
  exact ⟨hs, isCommMonObj_of_isProper_of_geometricallyIntegral A, MODA01.projective A⟩

end GeoVolumeTwo.MOD01
