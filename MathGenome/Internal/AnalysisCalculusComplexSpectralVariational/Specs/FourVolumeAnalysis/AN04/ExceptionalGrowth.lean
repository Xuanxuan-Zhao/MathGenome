import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set

def Specs.FourVolumeAnalysis.AN04.exceptionalGrowth : Prop :=
  ∀ U : ℝ → ℝ, ContinuousOn U (Ici 1) → MonotoneOn U (Ici 1) →
    (∀ r ∈ Ici (1 : ℝ), 1 ≤ U r) →
    MeasurableSet {r : ℝ | 1 ≤ r ∧ 2 * U r < U (r + 1 / U r)} ∧
    volume {r : ℝ | 1 ≤ r ∧ 2 * U r < U (r + 1 / U r)} ≤ 2
