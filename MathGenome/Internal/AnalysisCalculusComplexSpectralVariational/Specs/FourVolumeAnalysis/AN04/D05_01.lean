import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs

namespace Specs.FourVolumeAnalysis.AN04.D05_01

/-- Grönwall's area theorem. The constant term contributes zero to the sum. -/
def areaTheorem_type : Prop :=
  ∀ (g : ℂ → ℂ) (b : ℕ → ℂ),
    DifferentiableOn ℂ g {z | 1 < ‖z‖} →
    Set.InjOn g {z | 1 < ‖z‖} →
    (∀ z : ℂ, 1 < ‖z‖ →
      HasSum (fun n : ℕ => b (n+1) / z^(n+1)) (g z - (z + b 0))) →
    Summable (fun n : ℕ => (n : ℝ) * ‖b n‖ ^ 2) ∧
      (∑' n : ℕ, (n : ℝ) * ‖b n‖ ^ 2) ≤ 1

end Specs.FourVolumeAnalysis.AN04.D05_01
