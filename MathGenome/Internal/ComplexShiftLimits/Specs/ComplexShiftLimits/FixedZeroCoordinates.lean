import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CoordinateClasses

namespace ComplexShiftLimits.FixedZeroCoordinatesSpec

open RadialSpec (RadialLogWeights)
open RawCoordinatesSpec (RawCoordinates rawCoordinateRelation coordinateDegree)
open CoordinateClassesSpec (coordinateTop)
open PhaseModelSpec (PhaseModelData)

/-- At degree zero and fixed leading phase the observable relation fixes the
entire retained background. The Haar branch has no leading phase. -/
def fixedZeroCoordinatesStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (phase : PhaseModelData),
    coordinateDegree phase = 0 →
    ∀ C C' : RawCoordinates a phase,
      coordinateTop phase C.2 = coordinateTop phase C'.2 →
      rawCoordinateRelation a phase C C' → C = C'

end ComplexShiftLimits.FixedZeroCoordinatesSpec
