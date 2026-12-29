import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Specs.FourVolumes.EQ01

def dualLimit : Prop :=
  ∀ {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (_ : 1 < q) (_ : q ≠ ∞)
    {v : ℕ → α → ℝ} {u : α → ℝ} (hv : ∀ n, MemLp (v n) q μ)
    {M : ℝ} (_ : ∀ n, ‖(hv n).toLp (v n)‖ ≤ M)
    (_ : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (u x))),
    ∃ hu : MemLp u q μ, ‖hu.toLp u‖ ≤ M ∧
      ∀ L : Lp ℝ q μ →L[ℝ] ℝ,
        Tendsto (fun n => L ((hv n).toLp (v n))) atTop (𝓝 (L (hu.toLp u)))

end Specs.FourVolumes.EQ01
