import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ESmallCube
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.SmallPrimeCube

namespace ArithmeticShiftLaws.ESmallCube

open ComplexShiftLimits.Companion

theorem centred_bound : ESmallCubeSpec.centredBoundStatement :=
  SmallPrimeCube.centred_bound

theorem centred_bound_atTop : ESmallCubeSpec.centredBoundAtTopStatement :=
  SmallPrimeCube.centred_bound_atTop

end ArithmeticShiftLaws.ESmallCube
