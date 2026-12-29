import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C06_AVERAGING
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace JointExpansions.AN15.Duffing
open Set Real

abbrev Plane := ℝ × ℝ

def rot (t : ℝ) (x : Plane) : Plane :=
  (x.1 * cos t + x.2 * sin t, -x.1 * sin t + x.2 * cos t)

def phase (γ k : ℝ) (x : Plane) (τ : ℝ) : ℝ :=
  3*k/8 * (x.1^2 + x.2^2) * ∫ u in (0 : ℝ)..τ, exp (-2*γ*u)

def duffingExpected : Prop :=
  ∀ (γ k : ℝ) (x : Plane) (T : ℝ), 0 ≤ γ → 0 < T →
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ε ∈ Ioo 0 δ,
      ∃ y : ℝ → Plane,
        ODE.SolvesIVP 0 (T/ε) 0
          (fun _ z => (z.2, -z.1 - ε*(2*γ*z.2 + k*z.1^3))) x y ∧
        ODE.uniformErrorLE 0 (T/ε) y
          (fun t => exp (-γ*(ε*t)) • rot (t + phase γ k x (ε*t)) x) (C*ε)

end JointExpansions.AN15.Duffing
