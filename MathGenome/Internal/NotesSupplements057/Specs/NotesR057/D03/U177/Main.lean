import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch10.OneEndpoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Specs.NotesR057.D03.U177
open _root_.SingleVariableAnalysis.Riemann.Improper Real Filter

/-- R057-D03-177. Bounded oscillation of the proper cosine truncations. -/
def cosineOscillation : Prop :=
  let p : ℕ → RightIndex 0 ⊤ := fun k =>
    ⟨π / 2 + k * (2 * π), by positivity, WithTop.coe_lt_top _⟩
  let q : ℕ → RightIndex 0 ⊤ := fun k =>
    ⟨3 * π / 2 + k * (2 * π), by positivity, WithTop.coe_lt_top _⟩
  ∃ h : RightRegular .real cos 0 ⊤,
    let H : RightIndex 0 ⊤ → ℝ := RightTruncation .real cos 0 ⊤ h
    (∀ t, H t = sin t.val) ∧ (∀ t, |H t| ≤ 1) ∧
    Tendsto (fun k => (p k).val) atTop atTop ∧
    Tendsto (fun k => (q k).val) atTop atTop ∧
    (∀ k, H (p k) = 1) ∧ (∀ k, H (q k) = -1) ∧
    ¬ RightConverges .real cos 0 ⊤ ∧
    ¬ RightDivergesPos cos 0 ⊤ ∧ ¬ RightDivergesNeg cos 0 ⊤ ∧
    ¬ RightNormDiverges .real cos 0 ⊤

end Specs.NotesR057.D03.U177
