import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeWindows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeIntervals

namespace ComplexShiftLimits.Companion.CubeWindows

open CubeWindowsSpec
open LocalUniformity (CubeVertex ShortInterval finiteAverage)
open LocalUniformity.CubeSpec (intervalCubes position)

noncomputable section

/-- Integer cubes in `[0,m)`, including cubes with coincident vertices. -/
abbrev cubes : cubesType := OrdinaryV89.cubes

/-- The normalized Gowers norm on a zero-based block. -/
abbrev blockGowers : blockGowersType := OrdinaryV89.blockGowers

/-- The length-`m` window starting at `u` in the zero-extended row. -/
abbrev A : aType := OrdinaryV89.A

/-- The uniform cube norm on a finite additive group, in particular a finite cyclic group. -/
abbrev groupGowers := @LocalUniformity.CubeSpec.groupGowers

/-- The normalized cube norm on the integer points of `(x,x+H]`. -/
abbrev intervalGowers : intervalGowersType := LocalUniformity.CubeSpec.intervalGowers

theorem mem_cubes : memCubesStatement := OrdinaryV89.mem_cubes

theorem blockGowers_formula : blockGowersFormulaStatement := OrdinaryV89.blockGowers_formula

theorem groupGowers_formula : groupGowersFormulaStatement.{v} := by
  intro G _ _ s f
  simp only [groupGowersValue, LocalUniformity.CubeSpec.groupGowers,
    LocalUniformity.CubeSpec.groupCubeMean, finiteAverage, Fintype.expect_eq_sum_div_card]

theorem mem_realWindowCubes : memRealWindowCubesStatement := by
  intro s x H i h
  rw [LocalUniformity.Cube.mem_intervalCubes]
  refine forall_congr' fun ω => ?_
  exact LocalUniformity.mem_integers ⟨x, H⟩ (position i h ω)

theorem intervalGowers_translate : intervalGowersTranslateStatement := by
  intro s x H f
  change intervalGowers s ⟨x, H⟩ f =
    blockGowers s (Int.floor (x + H) - Int.floor x).toNat (fun i => f (Int.floor x + 1 + i))
  simpa only [ShortInterval.integers, Int.card_Ioc] using
    OrdinaryV89.CubeIntervals.translateGowers s ⟨x, H⟩ f

end

end ComplexShiftLimits.Companion.CubeWindows
