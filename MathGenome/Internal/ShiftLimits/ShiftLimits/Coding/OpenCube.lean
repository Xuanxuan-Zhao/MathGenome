import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.OpenCube
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineOpenCube

namespace ShiftLimits.Coding.OpenCube

open OrdinaryV89
open OpenCubeSpec

theorem parity_modulation : parityModulationStatement := by
  intro s m n hs _ _ b _
  exact AffineCubeNorm.intervalParity (blockInterval m)
    (fun i => zeroExtend b ((n : ℤ) + i)) hs

theorem oddPart_le : oddPartStatement :=
  AffineOpenCube.oddPart_cube_le

theorem open_row_le : openRowStatement :=
  AffineOpenCube.open_row_le

theorem open_cube_le : openCubeStatement :=
  AffineOpenCube.open_cube_le

end ShiftLimits.Coding.OpenCube
