import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section
open Complex MeasureTheory Set

namespace JointExpansions.AN14

def stirlingP2 (t : ℝ) : ℝ :=
  (Int.fract t ^ 2 - Int.fract t + 1 / 6) / 2

def slitLogGamma (z : ℂ) : ℂ :=
  (z - 1/2) * log z - z + (Real.log (2 * Real.pi) : ℂ) / 2 + 1/(12*z) -
    ∫ t : ℝ in Ioi 0, (stirlingP2 t : ℂ) / (z + t)^2

def Specs.slitLogGamma_spec : Prop :=
  DifferentiableOn ℂ slitLogGamma slitPlane ∧
  (∀ z ∈ slitPlane, IntegrableOn (fun t : ℝ => (stirlingP2 t : ℂ) / (z + t)^2) (Ioi 0) ∧
    exp (slitLogGamma z) = Gamma z) ∧
  ∀ x : ℝ, 0 < x → (slitLogGamma x).im = 0

end JointExpansions.AN14
