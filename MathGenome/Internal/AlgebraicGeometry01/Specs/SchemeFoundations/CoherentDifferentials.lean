import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialSheaf

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.CoherentDifferentials

/-- Relative differentials of a locally finite type morphism to a locally
Noetherian scheme form a coherent module sheaf on the source. -/
def coherent : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [IsLocallyNoetherian S],
    CoherentModules.IsCoherent (RelativeDifferentialSheaf.relativeDifferentials f)

end Specs.SchemeFoundations.CoherentDifferentials
