import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ACubeData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeWindows

namespace ArithmeticShiftLaws.ACubeData

open ACubeDataSpec
open ComplexShiftLimits.Companion
open LocalUniformity (finiteAverage)
open LocalUniformity.CubeSpec (cornerProduct intervalCubeMean)

noncomputable section

universe v

/-- Integer cubes in `[0,m)`, including coincident vertices. -/
abbrev cubes : cubesType := OrdinaryV89.cubes

/-- The interval Gowers norm with normalization by the actual cube count. -/
abbrev blockGowers : blockGowersType := OrdinaryV89.blockGowers

/-- Read the zero-extended arithmetic sequence from the signed start `u`. -/
def A : aType :=
  fun s m f u => blockGowers s m (fun i => OrdinaryV89.zeroExtend f (u + i))

/-- The Gowers norm with independent uniform base and steps on a finite additive group. -/
abbrev groupGowers : groupGowersType.{v} := @LocalUniformity.CubeSpec.groupGowers

/-- Integer cubes in the real window `(x,x+H]`, represented by the interval `⟨x, H⟩`. -/
abbrev intervalCubes : intervalCubesType := LocalUniformity.CubeSpec.intervalCubes

/-- The Gowers norm on the integer points in a real window. -/
abbrev intervalGowers : intervalGowersType := LocalUniformity.CubeSpec.intervalGowers

theorem mem_cubes : memCubesStatement :=
  CubeWindows.mem_cubes

theorem blockGowers_formula : blockGowersFormulaStatement :=
  CubeWindows.blockGowers_formula

theorem A_nat (s m : ℕ) (f : OrdinaryV89.ArithmeticSequence) (u : ℕ) :
    A s m f (u : ℤ) = OrdinaryV89.A s m f u :=
  rfl

theorem groupGowers_formula : groupGowersFormulaStatement.{v} :=
  CubeWindows.groupGowers_formula

theorem mem_intervalCubes : memIntervalCubesStatement :=
  CubeWindows.mem_realWindowCubes

theorem intervalGowers_formula : intervalGowersFormulaStatement := by
  intro s I f
  simp only [intervalGowersValue, CubeWindowsSpec.intervalGowersValue,
    LocalUniformity.CubeSpec.intervalGowers, intervalCubeMean, finiteAverage,
    Finset.expect_eq_sum_div_card, intervalCubesValue]

theorem intervalGowers_translate : intervalGowersTranslateStatement :=
  CubeWindows.intervalGowers_translate

end

end ArithmeticShiftLaws.ACubeData
