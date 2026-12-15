import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.WindowDefs
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeForms

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89

noncomputable section

namespace CubesDefs

abbrev CubeTuple := OrdinaryV89.CubeTuple
abbrev blockInterval := OrdinaryV89.blockInterval
abbrev cubes := OrdinaryV89.cubes
abbrev blockGowers := OrdinaryV89.blockGowers
abbrev A := OrdinaryV89.A
abbrev logCubeAverage := OrdinaryV89.logCubeAverage
abbrev Q := OrdinaryV89.Q
abbrev u := OrdinaryV89.u
abbrev C_s := OrdinaryV89.C_s
abbrev C := OrdinaryV89.C
abbrev dyadicCubeAverage := OrdinaryV89.dyadicCubeAverage
abbrev ordinaryWindows := OrdinaryV89.ordinaryWindows
abbrev U := OrdinaryV89.U
abbrev DistinctCubeShifts := @OrdinaryV89.DistinctCubeShifts
abbrev cubeCorrelation := @OrdinaryV89.cubeCorrelation
abbrev B := OrdinaryV89.B

end CubesDefs

theorem mem_cubes : CubesDefsSpec.memCubesStatement := by
  intro s m i h
  rw [cubes, LocalUniformity.Cube.mem_intervalCubes]
  refine forall_congr' fun ω => ?_
  let v := LocalUniformity.CubeSpec.position i h ω
  change v ∈ (blockInterval m).integers ↔ 0 ≤ v ∧ v < (m : ℤ)
  have hfloor : ⌊(-1 : ℝ) + (m : ℝ)⌋ = (m : ℤ) - 1 := by
    rw [add_comm, ← sub_eq_add_neg, ← Int.cast_one, Int.floor_sub_intCast]
    simp
  simp only [blockInterval, LocalUniformity.ShortInterval.integers, hfloor,
    Finset.mem_Ioc]
  norm_num
  omega

theorem blockGowers_formula : CubesDefsSpec.blockGowersFormulaStatement := by
  intro s m f
  simp only [blockGowers, LocalUniformity.CubeSpec.intervalGowers,
    LocalUniformity.CubeSpec.intervalCubeMean, LocalUniformity.finiteAverage,
    Finset.expect_eq_sum_div_card, cubes]

theorem logCubeAverage_eq : CubesDefsSpec.logCubeAverageEqStatement := by
  intro s m b x R hR
  exact (logAverage_mul x R hR (A s m b)).symm

theorem eventually_ordinaryWindows : CubesDefsSpec.eventuallyOrdinaryWindowsStatement := by
  intro P
  rw [ordinaryWindows, eventually_inf_principal, eventually_atTop]
  constructor
  · rintro ⟨⟨X₀, m₀⟩, h⟩
    refine ⟨X₀, max m₀ 1, le_max_right _ _, fun X m hX hm hmX => ?_⟩
    exact h (X, m) ⟨hX, (le_max_left _ _).trans hm⟩
      ⟨(le_max_right _ _).trans hm, hmX⟩
  · rintro ⟨X₀, m₀, _, h⟩
    exact ⟨(X₀, m₀), fun p hp hadm => h p.1 p.2 hp.1 hp.2 hadm.2⟩

theorem ordinaryLocalUniformity_iff : CubesDefsSpec.ordinaryLocalUniformityIffStatement := by
  intro b
  simp only [U, Metric.tendsto_nhds, dist_zero_right, Real.norm_eq_abs]
  refine forall_congr' fun s => imp_congr_right fun _ => forall_congr' fun ε =>
    imp_congr_right fun _ => ?_
  exact eventually_ordinaryWindows (fun X m => |dyadicCubeAverage s m b X| < ε)

end
end OrdinaryV89
