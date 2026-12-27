import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open MeasureTheory Filter Topology
open scoped unitInterval

namespace JointAnalysis.AN08.Kadec.Spec

/-- Unit vectors in the subspace, tested by every ambient continuous functional. -/
def weaklyNullUnits : Prop :=
  ∀ (p : ℝ) (_ : 2 < p),
    letI : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)⟩
    let E := Lp ℝ (ENNReal.ofReal p) (volume : Measure I)
    ∀ (Y : Submodule ℝ E), IsClosed (Y : Set E) → ¬ FiniteDimensional ℝ Y →
      ∃ f : ℕ → E, (∀ n, f n ∈ Y) ∧ (∀ n, ‖f n‖ = 1) ∧
        ∀ φ : E →L[ℝ] ℝ, Tendsto (fun n => φ (f n)) atTop (𝓝 0)

end JointAnalysis.AN08.Kadec.Spec
