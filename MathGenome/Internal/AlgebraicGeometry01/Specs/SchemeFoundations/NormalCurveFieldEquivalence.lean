import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.CategoryTheory.Equivalence
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.Specs.IntegralCurves
open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace)

namespace Specs.SchemeFoundations.NormalCurveFieldEquivalence

universe u

/-- The functor given by pullback at the generic point is an anti-equivalence. -/
def antiEquivalenceType : Prop :=
  ∀ (k : Type u) [Field k],
    ∃ e : (NormalProperCurve k)ᵒᵖ ≌ FieldExtension k, IsFunctionFieldFunctor e.functor

/-- Every normal proper curve over a field admits a closed immersion into finite
projective space over its specified ground field. -/
def projectiveType : Prop :=
  ∀ (k : Type u) [Field k] (X : NormalProperCurve k),
    ∃ (n : ℕ) (j : Over.mk X.structureMap ⟶ projectiveSpace (Spec (.of k)) n),
      IsClosedImmersion j.left

/-- The structure morphism of a normal proper curve over a perfect field is smooth. -/
def smoothType : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (X : NormalProperCurve k),
    Smooth X.structureMap

end Specs.SchemeFoundations.NormalCurveFieldEquivalence
