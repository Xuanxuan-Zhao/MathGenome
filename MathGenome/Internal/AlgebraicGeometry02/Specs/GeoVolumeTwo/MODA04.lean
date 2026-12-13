import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DivFamilies

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.MODA04

/-- The degree-d divisor functor on the whole category of k-schemes.
In degree zero the representative can be taken to be the base. -/
def represents : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : SchemeOverRing k),
    IsCurve X.hom → Smooth X.hom → ClassicallyProjective X.hom →
    GeometricallyIntegral X.hom → ∀ d : ℕ, ∃ H : SchemeOverRing k,
      (d = 0 → H = Over.mk (𝟙 _)) ∧ SmoothOfRelativeDimension d H.hom ∧
      IsProper H.hom ∧ GeometricallyIntegral H.hom ∧ schemeDimension H.left = d ∧
      Nonempty ((Divisor.presheaf X (some d)).RepresentableBy H)

end Specs.GeoVolumeTwo.MODA04
