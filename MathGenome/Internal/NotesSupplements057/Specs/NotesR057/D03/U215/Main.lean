import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D03.U215.Cells
import Mathlib.Analysis.Real.Sqrt

/-! R057-D03-215. The sign-changing limit comparison example. -/
open Filter Topology SingleVariableAnalysis.Riemann.Improper
namespace Specs.NotesR057.D03.U215

def comparison_example : Prop :=
  let g := stepValue (fun n => (-1 : ℝ)^n / Real.sqrt n)
  let f := stepValue (fun n => (-1 : ℝ)^n / Real.sqrt n + 1 / (n : ℝ))
  (∀ x : ℝ, 1 ≤ x → g x ≠ 0) ∧
  (∀ A : ℝ, ∃ x y : ℝ, A < x ∧ x < y ∧ 0 < g x ∧ 0 < f x ∧ g y < 0 ∧ f y < 0) ∧
  Tendsto (fun x => f x / g x) atTop (𝓝 1) ∧
  RightConverges .real g 1 ⊤ ∧ RightDivergesPos f 1 ⊤ ∧ ¬ RightConverges .real f 1 ⊤

end Specs.NotesR057.D03.U215
