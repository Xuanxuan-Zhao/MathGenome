import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.D1Orbit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.DilationOrbit

namespace ArithmeticShiftLaws.D1Orbit

open MeasureTheory
open ComplexShiftLimits.Companion
open DAffineDataSpec (reference)

theorem referenceLaw : D1OrbitSpec.referenceLawStatement :=
  DilationOrbit.referenceLaw

theorem prefixDensity : D1OrbitSpec.prefixDensityStatement :=
  DilationOrbit.prefixDensity

theorem partition : D1OrbitSpec.partitionStatement :=
  DilationOrbit.partition

theorem orbitBase : D1OrbitSpec.orbitBaseStatement :=
  DilationOrbit.orbitBase

theorem denominator : D1OrbitSpec.denominatorStatement :=
  DilationOrbit.denominator

theorem orbitFormula : D1OrbitSpec.orbitFormulaStatement := by
  intro k v A J 𝕜 _ F hF hbound
  exact DilationOrbit.orbitFormula A J F
    (show NullMeasurable F (reference A) from hF).aemeasurable hbound

theorem orbitConvergence : D1OrbitSpec.orbitConvergenceStatement := by
  intro k v A 𝕜 _ F hF hbound
  exact DilationOrbit.orbitConvergence A F
    (show NullMeasurable F (reference A) from hF).aemeasurable hbound

end ArithmeticShiftLaws.D1Orbit
