import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpDivide

namespace OrdinaryV89.SpectralCellsSpec

/-- The comparison on divided windows in LU §8. The retention exponent is
chosen before the exponent for the unit-grid obstruction. The selected bin
is the full half-open dyadic interval, even at the ends of the dividing band. -/
def comparisonStatement.{w, u, v} : Prop :=
  LocalUniformity.SpDivideSpec.comparisonStatement.{w, u, v}

end OrdinaryV89.SpectralCellsSpec
