import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open MeasureTheory

namespace JointAnalysis.AN08.Specs

def radMeasureType := Measure ℝ
def radMeasure : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

def rademacherType := ℕ → ℝ → ℝ

/-- Digit j for j ≥ 1, using terminating expansions. Level zero is constant
on [0,1). At 1 the formula gives +1 at every positive level. -/
def rademacher : ℕ → ℝ → ℝ := fun j x =>
  if ⌊(2 : ℝ) ^ j * x⌋₊ % 2 = 0 then 1 else -1

theorem measurable_rademacher (j : ℕ) : Measurable (rademacher j) := by
  exact (measurable_of_countable (f := fun k : ℕ =>
    if k % 2 = 0 then (1 : ℝ) else -1)).comp
      ((measurable_const.mul measurable_id).nat_floor)

def radClassType := ℕ → (ℝ →ₘ[radMeasure] ℝ)
def radClass : ℕ → (ℝ →ₘ[radMeasure] ℝ) := fun j =>
  AEEqFun.mk (rademacher j) (measurable_rademacher j).aestronglyMeasurable

end JointAnalysis.AN08.Specs
