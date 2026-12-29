import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D02_SECOND_AVERAGE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace JointExpansions.AN15.Averaging.Planar
open Real Set Filter Topology ODE

def forcing (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (cos t, sin t * sin z.1)

def u (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (sin t, -cos t * sin z.1)

def solution (T ε : ℝ) (a : ℝ × ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  SolvesIVP 0 (T / ε^2) 0 (fun t p => ε • forcing t p) a z

def meansType : Prop :=
  (∀ a, Function.Periodic (fun t => forcing t a) (2 * π) ∧
    mean (2 * π) forcing a = 0) ∧
  Second.Corrector (2 * π) u forcing ∧
  (∀ t a, DifferentiableAt ℝ (forcing t) a) ∧
  ∀ a, mean (2 * π) (fun t p => fderiv ℝ (forcing t) p (u t p)) a =
    (0, cos a.1 / 2)

def inducedDriftType : Prop :=
  ∀ T : ℝ, 0 < T →
    (∃ C > (0 : ℝ), ∃ η > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ a, (∃ z, solution T ε a z) ∧
        ∀ z, solution T ε a z → ∀ t ∈ Icc 0 (T / ε^2),
          (z t).1 = a.1 + ε * sin t ∧
          |(z t).2 - (a.2 + ε^2 * t * cos a.1 / 2)| ≤ C * ε) ∧
    ∀ y : ℝ, T / 2 ≠ 0 ∧
      ∃ z : ℝ → ℝ → ℝ × ℝ, (∀ᶠ ε in 𝓝[>] (0 : ℝ), solution T ε (0,y) (z ε)) ∧
        Tendsto (fun ε => (z ε (T / ε^2)).2 - y) (𝓝[>] 0) (𝓝 (T / 2))

end JointExpansions.AN15.Averaging.Planar
