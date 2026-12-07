import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralCurves

open AlgebraicGeometry CategoryTheory

namespace SchemeFoundations.Specs.NormalCurveExtension

open IntegralCurves
open IntegralSchemeDimension (functionFieldAlgebra)

universe u

/-- Every embedding of function fields over the ground field is the pullback
of exactly one morphism of normal proper curves. Morphisms in this category
are the dominant morphisms over the field, equivalently the nonconstant ones. -/
def existsUniqueCurveHomType : Prop :=
  ∀ (k : Type u) [Field k] (X Y : NormalProperCurve k),
    letI := functionFieldAlgebra X.structureMap
    letI := functionFieldAlgebra Y.structureMap
    ∀ i : Y.scheme.functionField →ₐ[k] X.scheme.functionField,
      ∃! f : X ⟶ Y,
        letI := f.property.2
        (genericStalkMap f.val).hom = i.toRingHom

end SchemeFoundations.Specs.NormalCurveExtension
