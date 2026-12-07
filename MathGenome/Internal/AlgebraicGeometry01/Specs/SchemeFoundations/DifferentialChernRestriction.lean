import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DifferentialChernClasses

universe u

namespace Specs.SchemeFoundations.DifferentialChernRestriction

open Specs.SchemeFoundations.DifferentialChernClasses

/-- The logarithmic differential class commutes with restriction to a closed
subscheme, with the restriction map compatible with all normalized ordered
affine Čech comparisons. -/
def ClosedRestriction : Prop :=
  ∀ c : ChernFamily.{u}, IsChernFamily c → ClosedCompatibility c

end Specs.SchemeFoundations.DifferentialChernRestriction
