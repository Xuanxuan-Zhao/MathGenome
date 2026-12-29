import MathGenome.Internal.LinearPDE.P201.Common.SpatialInterfaces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Filter Real Topology

namespace NotesR057.P201.U067

/-- R057-P2-01-067. The oscillatory datum in the heat recovery example. -/
noncomputable def phase {n : ℕ} (x : _root_.P201.Space n) : ℂ :=
  Complex.exp (↑(‖x‖ ^ 2 : ℝ) * Complex.I)

/-- R057-P2-01-067. Failure of global uniform continuity along a single ray. -/
def oscillationSpec : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    Continuous (@phase n) ∧ (∀ x : _root_.P201.Space n, ‖phase x‖ = 1) ∧
    (∃ C : ℝ, ∀ x : _root_.P201.Space n, ‖phase x‖ ≤ C) ∧
    ¬ UniformContinuous (@phase n) ∧
    ∃ u : _root_.P201.Space n, ‖u‖ = 1 ∧
      let x := fun k : ℕ => √((k : ℝ) * (2 * π)) • u
      let y := fun k : ℕ => √((k : ℝ) * (2 * π) + π) • u
      Tendsto (fun k => dist (x k) (y k)) atTop (𝓝 0) ∧
      ∀ k, phase (x k) = 1 ∧ phase (y k) = -1

end NotesR057.P201.U067
