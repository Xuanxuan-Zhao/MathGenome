import MathGenome.Internal.SingleVariableAnalysis.Specs.SingleVariableAnalysis.Ch09.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Specs.NotesR057.D03.U156
open Specs.SingleVariableAnalysis.Ch08.Integral

/-- R057-D03-156. The unit circle with constant real weight misses its mean. -/
def complexMeanCounterexample : Prop :=
  let b := 2 * Real.pi
  let f := fun t : ℝ => Complex.exp (↑t * Complex.I)
  let g := fun _ : ℝ => (1 : ℝ)
  ContinuousOn f (Set.Icc 0 b) ∧
  (∀ t : ℝ, ‖f t‖ = 1) ∧
  (∀ t ∈ Set.Icc 0 b, 0 ≤ g t) ∧
  ∃ hg : realIntegrableValue g 0 b,
  ∃ hfg : complexIntegrableValue (fun t => f t * (g t : ℂ)) 0 b,
    realIntegralValue g hg = b ∧
    complexIntegralValue _ hfg = 0 ∧
    ¬ ∃ c ∈ Set.Icc 0 b, complexIntegralValue _ hfg = f c * (realIntegralValue g hg : ℂ)

end Specs.NotesR057.D03.U156
