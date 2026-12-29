import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.UniformLimits
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Sign

open Filter SingleVariableAnalysis
open scoped Topology ContDiff
noncomputable section

namespace FourVolumes.AN01.SmoothAbs

def step (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
def approxAbs (k : ℕ) (x : ℝ) : ℝ := √(x ^ 2 + step k ^ 2)

end FourVolumes.AN01.SmoothAbs

open FourVolumes.AN01.SmoothAbs
namespace Specs.FourVolumes.AN01.SmoothAbs

def exampleResult : Prop :=
  (∀ k, ContDiff ℝ ∞ (approxAbs k)) ∧
  (∀ k x, 0 ≤ approxAbs k x - |x| ∧ approxAbs k x - |x| ≤ step k) ∧
  RealUniformConverges (fun k (x : Set.Icc (-1 : ℝ) 1) => approxAbs k x)
    (fun x => |x.val|) ∧
  (∀ k x, HasDerivAt (approxAbs k) (x / approxAbs k x) x) ∧
  (∀ k x, |deriv (approxAbs k) x| ≤ 1) ∧
  (∀ x, Tendsto (fun k => deriv (approxAbs k) x) atTop (𝓝 (Real.sign x))) ∧
  HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Set.Iic 0) 0 ∧
  HasDerivWithinAt (abs : ℝ → ℝ) 1 (Set.Ici 0) 0 ∧
  (¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0) ∧
  Tendsto step atTop (𝓝 0) ∧
  (∀ k, deriv (approxAbs k) 0 = 0 ∧ deriv (approxAbs k) (step k) = 1 / √2) ∧
  ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, |x - y| < δ →
        |deriv (approxAbs k) x - deriv (approxAbs k) y| < ε)

end Specs.FourVolumes.AN01.SmoothAbs
