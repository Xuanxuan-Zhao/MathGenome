import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Properness of projective space, GEO-01 Theorem 6.10. -/

open AlgebraicGeometry

namespace Specs.SchemeFoundations.ProperProjectiveSpace

universe u

/-- The structure morphism of relative projective space of any finite dimension
is proper over every scheme. -/
def ProperStatement : Prop :=
  ∀ (S : Scheme.{u}) (n : ℕ),
    IsProper (RelativeProjectiveSpace.projectiveSpace S n).hom

end Specs.SchemeFoundations.ProperProjectiveSpace
