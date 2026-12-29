import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryIntegral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.CubicData
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open MeasureTheory Complex Set
namespace JointExpansions.AN15.Rays
open Airy

def weight (L ζ : ℝ) := Real.exp (-2 * L * max ζ 0 ^ (3 / 2 : ℝ) / 3)

def factor (L ζ : ℝ) (t : ℂ) :=
  exp (L * Specs.JointExpansions.AN15.cubicPhase ζ t)

def radial (L ζ : ℝ) (k : ℕ) (u : ℂ) (r : ℝ) :=
  u * (r * u) ^ k * factor L ζ (r * u)

def truncated (ρ L ζ : ℝ) (k : ℕ) :=
  ∫ r in Ioc 0 ρ, radial L ζ k uPlus r - radial L ζ k uMinus r

def Expected : Prop :=
  ∀ ρ ζ₀ : ℝ, 0 < ρ → 0 < ζ₀ → ζ₀ < ρ^2 / 100 →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L ζ : ℝ, 1 ≤ L → |ζ| ≤ ζ₀ →
    let B := C * (weight L ζ * Real.exp (-c * L))
    let z : ℂ := ↑(L ^ (2 / 3 : ℝ) * ζ)
    ‖truncated ρ L ζ 0 - 2 * Real.pi * I * ↑(L ^ (-1 / 3 : ℝ)) * Ai z‖ ≤ B ∧
    ‖truncated ρ L ζ 1 - (-2 * Real.pi * I * ↑(L ^ (-2 / 3 : ℝ)) * deriv Ai z)‖ ≤ B ∧
    ∀ u : ℂ, u = uPlus ∨ u = uMinus → ‖factor L ζ (ρ * u)‖ ≤ B

end JointExpansions.AN15.Rays
