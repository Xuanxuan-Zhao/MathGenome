import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralCurves
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.Specs.IntegralCurves (NormalProperCurve nonconstant genericStalkMap)

universe u

namespace SchemeFoundations.Specs.FiniteMapsOfNormalCurves

/-- A nonconstant map of normal proper curves over a field is finite locally free
of rank the degree of the extension induced on the generic stalks.
Finite locally free is expressed as finite, flat and locally of finite presentation. -/
def finiteLocallyFreeDegreeType : Prop :=
  ∀ {k : Type u} [Field k] (X Y : NormalProperCurve k) (f : X.scheme ⟶ Y.scheme),
    f ≫ Y.structureMap = X.structureMap →
    nonconstant f →
    ∃ h : IsDominant f,
      letI : IsDominant f := h
      letI : Algebra Y.scheme.functionField X.scheme.functionField :=
        (genericStalkMap f).hom.toAlgebra
      IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f ∧
        Module.Finite Y.scheme.functionField X.scheme.functionField ∧
        ∀ y : Y.scheme,
          f.finrank y = Module.finrank Y.scheme.functionField X.scheme.functionField

end SchemeFoundations.Specs.FiniteMapsOfNormalCurves
