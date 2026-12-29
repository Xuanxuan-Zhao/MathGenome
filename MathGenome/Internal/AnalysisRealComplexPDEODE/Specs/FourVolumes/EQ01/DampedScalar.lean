import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DampedModes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace FourVolumes.EQ01

def DampedIVP (z x y : ℝ) (f : ℝ → ℝ) : Prop :=
  f 0 = x ∧ deriv f 0 = y ∧ ∀ r : ℝ,
    HasDerivAt f (deriv f r) r ∧
    HasDerivAt (deriv f) (-deriv f r - z * f r) r ∧
    HasDerivAt (fun s => |deriv f s|^2 + z * |f s|^2) (-2 * |deriv f r|^2) r

def dampedIVPsSpec : Prop := ∀ z : ℝ,
  DampedIVP z 1 0 (dampedF₀ z) ∧ DampedIVP z 0 1 (dampedF₁ z)

def dampedFormulasSpec : Prop := ∀ z r : ℝ, 0 ≤ z → z ≤ 1/8 → 0 ≤ r →
  let a := (1 - Real.sqrt (1 - 4*z))/2
  let b := 1 - a
  dampedF₁ z r = (Real.exp (-a*r) - Real.exp (-b*r))/(b-a) ∧
  dampedF₀ z r = Real.exp (-a*r) + a * dampedF₁ z r

def dampedBoundsSpec : Prop := ∀ z r : ℝ, 0 ≤ z → 0 ≤ r →
  |dampedF₀ z r - Real.exp (-z*r)| ≤ 16 * min z 1 ∧
  |dampedF₁ z r| ≤ 16 ∧ |dampedF₀ z r| ≤ 1 ∧ Real.sqrt z * |dampedF₁ z r| ≤ 1

end FourVolumes.EQ01
