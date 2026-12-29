import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BesselSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped Real
open Filter Complex
namespace JointExpansions.AN15.Specs

def jzero : Prop :=
  (∀ x : ℝ, besselJ 0 x = (2 * (π : ℂ))⁻¹ *
    ∫ t : ℝ in -π..π, exp (I * x * Real.cos t)) ∧
  (∀ w : ℂ, HasSum (fun k : ℕ => (-1 : ℂ)^k * (w / 2)^(2*k) / (k.factorial : ℂ)^2)
    (besselJ 0 w)) ∧
  (fun x : ℝ => besselJ 0 x - ↑(Real.sqrt (2 / (π*x)) * Real.cos (x - π/4))) =O[atTop]
    (fun x : ℝ => x ^ ((-3 : ℝ)/2))

end JointExpansions.AN15.Specs
